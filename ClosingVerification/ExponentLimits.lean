module

public import ClosingVerification.ExponentMeasure
public import ClosingVerification.ExponentBlocks
public import ClosingVerification.ExponentCones
public import ClosingVerification.ManePoint

@[expose] public section
/-! Mark the finite segments with a two-sided binary sequence. The
forward and backward inequalities are closed on the compact marked
charts. A unit vector in the central line is retained at the same time
for every marked return and every exponential tolerance. -/

noncomputable section
open MeasureTheory Function Filter Set
open scoped Topology ENNReal
namespace Closing.Fold.Exponent
open Global Mane
set_option maxHeartbeats 1200000
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
set_option backward.isDefEq.respectTransparency false

abbrev Tagged := M × (ℤ → Bool)
abbrev Derivs := ℕ → Ends → Ends →L[ℝ] Ends

def shift (g : M → M) (p : Tagged) : Tagged := (g p.1, fun z => p.2 (z+1))

theorem shift_cont {g : M → M} (hg : Continuous g) : Continuous (shift g) :=
  (hg.comp continuous_fst).prodMk
    (continuous_pi fun z => (continuous_apply (z+1)).comp continuous_snd)

theorem shift_iter (g : M → M) (p : Tagged) (n : ℕ) :
    (shift g)^[n] p = (g^[n] p.1,fun z => p.2 (z+n)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iterate_succ_apply',ih,iterate_succ_apply']
    simp only [shift, Nat.cast_succ]
    exact Prod.ext rfl (funext fun z => congrArg p.2 (by omega))

def Runs (g : M → M) (K : Set Ends) (enc : Ends → M) (F : Derivs)
    (B : ℝ → ℝ) (c : ℝ) : Prop :=
  ∀ m : ℕ, ∃ (N : ℕ) (x : M) (I : Finset ℕ) (X w : ℕ → Ends), m < N ∧
    (∀ i ∈ I, i < N ∧ X i ∈ K ∧ g^[i] x = enc (X i) ∧ w i ≠ 0) ∧
    (∀ i ∈ I, ∀ j ∈ I, i ≤ j →
      (∀ v, Growth (j-i) v (F (j-i) (X i) v)) ∧
      F (j-i) (X i) (w i) = w j ∧
      (∀ α : ℝ, 1 < α → Within (B α * α^(j-i)) ‖w i‖ ‖w j‖)) ∧ c * N ≤ I.card

structure Coordinates (g : M ≃ₜ M) (K : Set Ends) (enc : Ends → M) (dec : M → Ends)
    (F R : Derivs) : Prop where
  compact : IsCompact K
  cont : Continuous enc
  decode : ∀ x ∈ K, dec (enc x) = x
  recover : ∀ x ∈ K, ContinuousAt dec (enc x)
  forward : ∀ {n x y}, x ∈ K → y ∈ K → g^[n] (enc x) = enc y → ContinuousAt (F n) x
  backward : ∀ {n x y}, x ∈ K → y ∈ K → g^[n] (enc x) = enc y → ContinuousAt (R n) y
  left : ∀ {n x y}, x ∈ K → y ∈ K → g^[n] (enc x) = enc y → LeftInverse (R n y) (F n x)
  right : ∀ {n x y}, x ∈ K → y ∈ K → g^[n] (enc x) = enc y → LeftInverse (F n x) (R n y)

def Expand (P : Ends → Prop) (n : ℕ) (A : Ends →L[ℝ] Ends) : Prop :=
  ∀ z, P z → P (A z) ∧ 2^n * ‖z‖ ≤ ‖A z‖

def Passage (L : Set M) (dec : M → Ends) (B : ℝ → ℝ)
    (P Q : Ends → Prop) (F R : Derivs) (n : ℕ) (x y : M) (v : Ends) : Prop :=
  y ∈ L ∧ Expand P n (F n (dec x)) ∧ Expand Q n (R n (dec y)) ∧
    ∀ α : ℝ, 1 < α → Within (B α * α^n) ‖v‖ ‖F n (dec x) v‖

def Central (g : M ≃ₜ M) (L : Set M) (dec : M → Ends) (F R : Derivs)
    (B : ℝ → ℝ) (p : Tagged) (v : Ends) : Prop :=
  p.2 0 = true ∧ p.1 ∈ L ∧ ‖v‖ = 1 ∧
  (∀ n : ℕ, p.2 n = true →
    Passage L dec B Plus Minus F R n p.1 (g^[n] p.1) v) ∧
  (∀ n : ℕ, p.2 (-(n : ℤ)) = true →
    Passage L dec B Minus Plus R F n p.1 (g.symm^[n] p.1) v)

def Marked (g : M ≃ₜ M) (L : Set M) (dec : M → Ends) (F R : Derivs)
    (B : ℝ → ℝ) : Set Tagged :=
  {p | ∃ v, Central g L dec F R B p v}

variable {g : M ≃ₜ M} {K : Set Ends} {enc : Ends → M} {dec : M → Ends}
    {F R : Derivs} {B : ℝ → ℝ} {c : ℝ}

private theorem plus_closed : IsClosed {x | Plus x} :=
  isClosed_le continuous_norm (continuous_snd.comp continuous_snd).norm

private theorem minus_closed : IsClosed {x | Minus x} :=
  isClosed_le continuous_norm (continuous_fst.comp continuous_snd).norm

private theorem apply_tends {Z : Type*} {l : Filter Z}
    {A : Z → Ends →L[ℝ] Ends} {a : Ends →L[ℝ] Ends}
    {x : Z → Ends} {y : Ends} (h : Tendsto A l (𝓝 a))
    (hx : Tendsto x l (𝓝 y)) : Tendsto (fun z => A z (x z)) l (𝓝 (a y)) := by
  have he : ContinuousAt (fun z : (Ends →L[ℝ] Ends) × Ends => z.1 z.2) (a,y) :=
    continuous_fst.continuousAt.clm_apply continuous_snd.continuousAt
  exact he.tendsto.comp (h.prodMk_nhds hx)

private theorem expand_limit {Z : Type*} {l : Filter Z} [l.NeBot]
    {A : Z → Ends →L[ℝ] Ends} {a : Ends →L[ℝ] Ends}
    {n : ℕ} {P : Ends → Prop} (hP : IsClosed {z | P z})
    (ha : Tendsto A l (𝓝 a)) (h : ∀ᶠ z in l, Expand P n (A z)) : Expand P n a := by
  intro v hv
  have ht := apply_tends ha (tendsto_const_nhds (x := v))
  exact ⟨hP.mem_of_tendsto ht (h.mono fun _ hh => (hh v hv).1),
    ge_of_tendsto ht.norm (h.mono fun _ hh => (hh v hv).2)⟩


private theorem back_eq {n : ℕ} {x y : M} (h : g^[n] x = y) : g.symm^[n] y = x := by
  rw [← h]
  exact (show LeftInverse g.symm g from g.symm_apply_apply).iterate n x

theorem Coordinates.symm (h : Coordinates g K enc dec F R) :
    Coordinates g.symm K enc dec R F := by
  have u : ∀ {n : ℕ} {x y : M}, g.symm^[n] x = y → g^[n] y = x :=
    fun {_ _ _} h => back_eq (g := g.symm) h
  exact ⟨h.compact,h.cont,h.decode,h.recover,
    fun hx hy hxy => h.backward hy hx (u hxy),
    fun hx hy hxy => h.forward hy hx (u hxy),
    fun hx hy hxy => h.right hy hx (u hxy),
    fun hx hy hxy => h.left hy hx (u hxy)⟩

private theorem pass_limit {Z : Type*} {l : Filter Z} [l.NeBot]
    {n : ℕ} {P Q : Ends → Prop} {a : Z → M} {v : Z → Ends} {x : M} {w : Ends}
    (H : Coordinates g K enc dec F R)
    (hP : IsClosed {z | P z}) (hQ : IsClosed {z | Q z})
    (ha : Tendsto a l (𝓝 x)) (hv : Tendsto v l (𝓝 w)) (hx : x ∈ enc '' K)
    (h : ∀ᶠ z in l, Passage (enc '' K) dec B P Q F R n (a z) (g^[n] (a z)) (v z)) :
    Passage (enc '' K) dec B P Q F R n x (g^[n] x) w := by
  have hg : Tendsto (fun z => g^[n] (a z)) l (𝓝 (g^[n] x)) :=
    (g.continuous.iterate n).continuousAt.tendsto.comp ha
  have hy := (H.compact.image H.cont).isClosed.mem_of_tendsto hg (h.mono fun _ h' => h'.1)
  have hs : ContinuousAt (F n ∘ dec) x ∧ ContinuousAt (R n ∘ dec) (g^[n] x) := by
    obtain ⟨x,hx,rfl⟩ := hx
    obtain ⟨y,hy,he⟩ := hy
    rw [← he]
    exact ⟨(H.forward hx hy he.symm).comp_of_eq (H.recover x hx) (H.decode x hx),
      (H.backward hx hy he.symm).comp_of_eq (H.recover y hy) (H.decode y hy)⟩
  have hF : Tendsto (fun z => F n (dec (a z))) l (𝓝 (F n (dec x))) := hs.1.tendsto.comp ha
  have hR : Tendsto (fun z => R n (dec (g^[n] (a z)))) l (𝓝 (R n (dec (g^[n] x)))) :=
    hs.2.tendsto.comp hg
  refine ⟨hy,expand_limit hP hF (h.mono fun _ h' => h'.2.1),
      expand_limit hQ hR (h.mono fun _ h' => h'.2.2.1),?_⟩
  intro α hα
  have ht := (apply_tends hF hv).norm
  exact ⟨le_of_tendsto_of_tendsto hv.norm (tendsto_const_nhds.mul ht)
      (h.mono fun _ h' => (h'.2.2.2 α hα).1),
    le_of_tendsto_of_tendsto ht (tendsto_const_nhds.mul hv.norm)
      (h.mono fun _ h' => (h'.2.2.2 α hα).2)⟩

theorem compact_marked (H : Coordinates g K enc dec F R) (B : ℝ → ℝ) :
    IsCompact (Marked g (enc '' K) dec F R B) := by
  let A := {z : Tagged × Ends | Central g (enc '' K) dec F R B z.1 z.2}
  have hclosed : IsClosed A := by
    refine isClosed_iff_forall_filter.mpr ?_
    intro z l hl hh ht
    have he : ∀ᶠ t in l, Central g (enc '' K) dec F R B t.1 t.2 :=
      le_principal_iff.mp hh
    have hz : Tendsto id l (𝓝 z) := tendsto_id'.mpr ht
    have hx : Tendsto (fun t : Tagged × Ends => t.1.1) l (𝓝 z.1.1) :=
      (continuous_fst.comp continuous_fst).continuousAt.tendsto.comp hz
    have hv : Tendsto (fun t : Tagged × Ends => t.2) l (𝓝 z.2) :=
      continuous_snd.continuousAt.tendsto.comp hz
    have hb (j : ℤ) : ∀ᶠ t in l, t.1.2 j = z.1.2 j := by
      have heval : Continuous (fun t : Tagged × Ends => t.1.2 j) :=
        (continuous_apply j).comp (continuous_snd.comp continuous_fst)
      exact (heval.continuousAt.tendsto.comp hz).eventually
        ((isOpen_discrete {z.1.2 j}).mem_nhds (mem_singleton _))
    have hk := (H.compact.image H.cont).isClosed.mem_of_tendsto hx (he.mono fun _ h => h.2.1)
    obtain ⟨p,hp,h0⟩ := (he.and (hb 0)).exists
    refine ⟨h0.symm.trans hp.1,hk,?_,?_,?_⟩
    · exact isClosed_singleton.mem_of_tendsto hv.norm (he.mono fun _ h => h.2.2.1)
    · intro n hn
      exact pass_limit H plus_closed minus_closed hx hv hk
        ((he.and (hb n)).mono fun _ hh => hh.1.2.2.2.1 n (hh.2.trans hn))
    · intro n hn
      exact pass_limit H.symm minus_closed plus_closed hx hv hk
        ((he.and (hb (-(n : ℤ)))).mono fun _ hh => hh.1.2.2.2.2 n (hh.2.trans hn))
  have hca : IsCompact A := by
    refine (isCompact_univ.prod (isCompact_sphere (0 : Ends) 1)).of_isClosed_subset hclosed ?_
    intro z hz
    exact ⟨mem_univ _,by rw [Metric.mem_sphere,dist_zero_right]; exact hz.2.2.1⟩
  have he : Marked g (enc '' K) dec F R B = Prod.fst '' A := by
    ext p
    exact ⟨fun ⟨v,hv⟩ => ⟨(p,v),hv,rfl⟩,fun ⟨z,hz,hp⟩ => hp ▸ ⟨z.2,hz⟩⟩
  rw [he]
  exact hca.image continuous_fst


private theorem Within.scale {A x y t : ℝ} (h : Within A x y) (ht : 0 ≤ t) :
    Within A (t*x) (t*y) := by
  constructor
  · rw [mul_left_comm A t]
    exact mul_le_mul_of_nonneg_left h.1 ht
  · rw [mul_left_comm A t]
    exact mul_le_mul_of_nonneg_left h.2 ht

private theorem bi_pass {x y u v : Ends} {n : ℕ} (H : Coordinates g K enc dec F R)
    (hx : x ∈ K) (hy : y ∈ K) (he : g^[n] (enc x) = enc y)
    (hg : ∀ z, Growth n z (F n x z)) (hw : F n x u = v)
    (hp : ∀ α : ℝ, 1 < α → Within (B α * α^n) ‖u‖ ‖v‖) (t : ℝ) :
    Passage (enc '' K) dec B Plus Minus F R n (enc x) (enc y) (t • u) ∧
    Passage (enc '' K) dec B Minus Plus R F n (enc y) (enc x) (t • v) := by
  have h1 : Expand Plus n (F n x) := fun z => (hg z).1
  have h2 : Expand Minus n (R n y) := by
    intro z
    have h := (hg (R n y z)).2
    rw [H.right hx hy he z] at h
    exact h
  have hw' : R n y v = u := by rw [← hw,H.left hx hy he u]
  unfold Passage
  rw [H.decode x hx,H.decode y hy]
  refine ⟨⟨mem_image_of_mem enc hy,h1,h2,?_⟩,⟨mem_image_of_mem enc hx,h2,h1,?_⟩⟩
  · intro α hα
    rw [map_smul,hw,norm_smul,norm_smul]
    exact (hp α hα).scale (norm_nonneg _)
  · intro α hα
    rw [map_smul,hw',norm_smul,norm_smul]
    exact (hp α hα).symm.scale (norm_nonneg _)

def labels (I : Finset ℕ) (z : ℤ) := decide (0 ≤ z ∧ z.toNat ∈ I)

/-- Tag one run separately, for a specified sequence of empirical measures. -/
theorem tag_run (H : Coordinates g K enc dec F R) {N : ℕ} {x : M} {I : Finset ℕ}
    {X w : ℕ → Ends}
    (hI : ∀ i ∈ I, i < N ∧ X i ∈ K ∧ g^[i] x = enc (X i) ∧ w i ≠ 0)
    (hp : ∀ i ∈ I, ∀ j ∈ I, i ≤ j →
      (∀ v, Growth (j-i) v (F (j-i) (X i) v)) ∧
      F (j-i) (X i) (w i) = w j ∧
      (∀ α : ℝ, 1 < α → Within (B α * α^(j-i)) ‖w i‖ ‖w j‖)) :
    ∀ i ∈ I, i < N ∧ (shift g)^[i] (x, labels I) ∈ Marked g (enc '' K) dec F R B := by
  let tag := labels I
  intro i hi
  obtain ⟨hin,hK,hx,hwi⟩ := hI i hi
  let t := ‖w i‖⁻¹
  have hu : ‖t • w i‖ = 1 := by
    have hn := norm_pos_iff.mpr hwi
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (show 0 < t by unfold t; positivity)]
    exact inv_mul_cancel₀ hn.ne'
  rw [shift_iter]
  change i < N ∧ ∃ v, Central g (enc '' K) dec F R B (g^[i] x,fun z => tag (z+i)) v
  rw [hx]
  refine ⟨hin,t • w i,?_,mem_image_of_mem enc hK,hu,?_,?_⟩
  · simp [tag,labels,hi]
  · intro n hn
    change tag ((n : ℤ)+i) = true at hn
    have hj : n+i ∈ I := by
      have htag : 0 ≤ (n : ℤ)+i ∧ ((n : ℤ)+i).toNat ∈ I := of_decide_eq_true hn
      rw [show n+i = ((n : ℤ)+i).toNat by omega]
      exact htag.2
    obtain ⟨_,hK',hx',_⟩ := hI _ hj
    have he : g^[n] (enc (X i)) = enc (X (n+i)) := by rw [← hx,←iterate_add_apply,hx']
    have hh := hp i hi (n+i) hj (by omega)
    rw [Nat.add_sub_cancel] at hh
    rw [he]
    exact (bi_pass H hK hK' he hh.1 hh.2.1 hh.2.2 t).1
  · intro n hn
    change tag (-(n : ℤ)+i) = true at hn
    have hn' : 0 ≤ -(n : ℤ)+i ∧ (-(n : ℤ)+i).toNat ∈ I := of_decide_eq_true hn
    have hj : i-n ∈ I := by
      rw [show i-n = (-(n : ℤ)+i).toNat by omega]
      exact hn'.2
    obtain ⟨_,hK',hx',_⟩ := hI _ hj
    have he : g^[n] (enc (X (i-n))) = enc (X i) := by
      rw [← hx',←iterate_add_apply,show n+(i-n)=i by omega,hx]
    have hh := hp (i-n) hj i hi (by omega)
    rw [show i-(i-n)=n by omega] at hh
    rw [back_eq he]
    exact (bi_pass H hK' hK he hh.1 hh.2.1 hh.2.2 t).2

private theorem runs_segments (H : Coordinates g K enc dec F R) (h : Runs g K enc F B c) :
    FiniteVisits.Segments (shift g) (Marked g (enc '' K) dec F R B) c := by
  intro m
  obtain ⟨N,x,I,X,w,hN,hI,hp,hc⟩ := h m
  exact ⟨N,(x,labels I),I,hN,tag_run H hI hp,hc⟩

/-- The same ergodic lift retains the marked inequalities and the lower
density. Its first projection is ergodic for the given map. -/
theorem ergodic_marked (H : Coordinates g K enc dec F R) (h : Runs g K enc F B c) :
    ∃ ν : ProbabilityMeasure Tagged, Ergodic (shift g) (ν : Measure Tagged) ∧
      Ergodic (g : M → M) ((ν.map Prod.fst : ProbabilityMeasure M) : Measure M) ∧
      ENNReal.ofReal c ≤ (ν : Measure Tagged) (Marked g (enc '' K) dec F R B) ∧
      ENNReal.ofReal c ≤ ((ν.map Prod.fst : ProbabilityMeasure M) : Measure M) (enc '' K) := by
  let _ : MetricSpace (ℤ → Bool) := TopologicalSpace.metrizableSpaceMetric _
  have hg := shift_cont g.continuous
  have hK := compact_marked H B
  obtain ⟨μ,hi,hm⟩ := FiniteVisits.invariant hg hK (runs_segments H h)
  obtain ⟨ν,hν,hb⟩ := Mane.ergodic_max hg hK μ hi
  have hproj : MeasurePreserving Prod.fst (ν : Measure Tagged)
      ((ν.map Prod.fst : ProbabilityMeasure M) : Measure M) := ⟨measurable_fst,rfl⟩
  refine ⟨ν,hν,hproj.ergodic_of_ergodic_semiconj hν g.continuous.measurable
    (fun _ => rfl),hm.trans hb,?_⟩
  rw [← hproj.map_eq,Measure.map_apply measurable_fst (H.compact.image H.cont).measurableSet]
  apply (hm.trans hb).trans
  apply measure_mono
  rintro p ⟨v,hv⟩
  exact hv.2.1

#print axioms ergodic_marked


variable {p : Tagged} {v u : Ends} {L : Set M}

def shiftEquiv (g : M ≃ₜ M) : Tagged ≃ₜ Tagged where
  toFun := shift g
  invFun p := (g.symm p.1,fun z => p.2 (z-1))
  left_inv p := by simp [shift]
  right_inv p := by simp [shift]
  continuous_toFun := shift_cont g.continuous
  continuous_invFun := (g.symm.continuous.comp continuous_fst).prodMk
    (continuous_pi fun z => (continuous_apply (z-1)).comp continuous_snd)

private theorem shift_back_iter (g : M ≃ₜ M) (p : Tagged) (n : ℕ) :
    (shiftEquiv g).symm^[n] p = (g.symm^[n] p.1,fun z => p.2 (z-n)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iterate_succ_apply',ih,iterate_succ_apply']
    change (_,fun z : ℤ => p.2 (z-1-n)) = (_,fun z : ℤ => p.2 (z-↑(n+1 : ℕ)))
    exact Prod.ext rfl (funext fun z => congrArg p.2 (by omega))

def Frequent (p : Tagged) : Prop :=
  (∃ᶠ n : ℕ in atTop, p.2 n = true) ∧ (∃ᶠ n : ℕ in atTop, p.2 (-(n : ℤ)) = true)

theorem frequent_ae {ν : ProbabilityMeasure Tagged}
    (hν : Ergodic (shift g) (ν : Measure Tagged)) :
    ∀ᵐ p ∂(ν : Measure Tagged), p.2 0 = true → Frequent p := by
  have hs : MeasurePreserving (shiftEquiv g).symm (ν : Measure Tagged) ν :=
    MeasurePreserving.symm (shiftEquiv g).toMeasurableEquiv hν.toMeasurePreserving
  let U : Set Tagged := {p | p.2 0 = true}
  have heval : Continuous (fun p : Tagged => p.2 0) :=
    (continuous_apply (0 : ℤ)).comp continuous_snd
  have hU : IsOpen U := (isOpen_discrete ({true} : Set Bool)).preimage heval
  filter_upwards [hν.toMeasurePreserving.conservative.ae_frequently_mem_of_mem_nhds,
    hs.conservative.ae_frequently_mem_of_mem_nhds] with p h₁ h₂ hp
  constructor
  · refine (h₁ U (hU.mem_nhds hp)).mono ?_
    intro n hn
    simpa only [U,mem_ofPred_eq,shift_iter,zero_add] using hn
  · refine (h₂ U (hU.mem_nhds hp)).mono ?_
    intro n hn
    simpa only [U,mem_ofPred_eq,shift_back_iter,zero_sub] using hn

/-- Subexponential upper estimates in both directions at marked times. -/
def Slow (dec : M → Ends) (F R : Derivs) (p : Tagged) (u : Ends) : Prop :=
  ∀ α : ℝ, 1 < α → ∃ D : ℝ,
    (∀ n : ℕ, p.2 n = true → ‖F n (dec p.1) u‖ ≤ D * α^n) ∧
    (∀ n : ℕ, p.2 (-(n : ℤ)) = true → ‖R n (dec p.1) u‖ ≤ D * α^n)

theorem Central.slow (h : Central g L dec F R B p v) : Slow dec F R p v := by
  intro α hα
  refine ⟨B α,?_,?_⟩
  · intro n hn
    simpa only [h.2.2.1,mul_one] using ((h.2.2.2.1 n hn).2.2.2 α hα).2
  · intro n hn
    simpa only [h.2.2.1,mul_one] using ((h.2.2.2.2 n hn).2.2.2 α hα).2

theorem Slow.smul (h : Slow dec F R p u) (t : ℝ) : Slow dec F R p (t • u) := by
  intro α hα
  obtain ⟨D,h₁,h₂⟩ := h α hα
  refine ⟨‖t‖*D,?_,?_⟩
  · intro n hn
    rw [map_smul,norm_smul,mul_assoc]
    exact mul_le_mul_of_nonneg_left (h₁ n hn) (norm_nonneg _)
  · intro n hn
    rw [map_smul,norm_smul,mul_assoc]
    exact mul_le_mul_of_nonneg_left (h₂ n hn) (norm_nonneg _)

theorem Slow.sub (h : Slow dec F R p u) (h' : Slow dec F R p v) :
    Slow dec F R p (u-v) := by
  intro α hα
  obtain ⟨D,h₁,h₂⟩ := h α hα
  obtain ⟨D',h₃,h₄⟩ := h' α hα
  refine ⟨D+D',?_,?_⟩
  · intro n hn
    rw [map_sub,add_mul]
    exact (norm_sub_le _ _).trans (add_le_add (h₁ n hn) (h₃ n hn))
  · intro n hn
    rw [map_sub,add_mul]
    exact (norm_sub_le _ _).trans (add_le_add (h₂ n hn) (h₄ n hn))

private theorem no_exp_growth {D x : ℝ} (hx : 0 < x)
    (h : ∃ᶠ n : ℕ in atTop, 2^n * x ≤ D * (3/2 : ℝ)^n) : False := by
  obtain ⟨N,hN⟩ := pow_unbounded_of_one_lt (D / x) (by norm_num : 1 < (2 : ℝ) / (3/2))
  obtain ⟨n,hn,hg⟩ := frequently_atTop.mp h N
  have h' := hN.trans_le (pow_le_pow_right₀ (by norm_num : 1 ≤ (2 : ℝ) / (3/2)) hn)
  rw [div_pow,div_lt_div_iff₀ hx (by positivity)] at h'
  exact h'.not_ge hg


/-- The opposing expanding cones leave at most one slow dimension. -/
theorem Central.scalar_ne (h : Central g L dec F R B p v) (hp : Frequent p)
    (hu : Slow dec F R p u) (h0 : u ≠ 0) : u.1 ≠ 0 := by
  intro hs
  obtain ⟨D,h₁,h₂⟩ := hu (3/2) (by norm_num)
  have hn := norm_pos_iff.mpr h0
  rcases le_total ‖u.2.1‖ ‖u.2.2‖ with hle|hle
  · have hx : Plus u := by
      unfold Plus
      rw [Prod.norm_def,Prod.norm_def,hs,norm_zero]
      exact max_le (norm_nonneg _) (max_le hle le_rfl)
    exact no_exp_growth (D := D) hn (hp.1.mono fun n hmark =>
      ((h.2.2.2.1 n hmark).2.1 u hx).2.trans (h₁ n hmark))
  · have hx : Minus u := by
      unfold Minus
      rw [Prod.norm_def,Prod.norm_def,hs,norm_zero]
      exact max_le (norm_nonneg _) (max_le le_rfl hle)
    exact no_exp_growth (D := D) hn (hp.2.mono fun n hmark =>
      ((h.2.2.2.2 n hmark).2.1 u hx).2.trans (h₂ n hmark))

theorem Central.unique_line (h : Central g L dec F R B p v) (hp : Frequent p) :
    v.1 ≠ 0 ∧ ∀ u, Slow dec F R p u ↔ ∃ t : ℝ, u = t • v := by
  have hv : v.1 ≠ 0 := h.scalar_ne hp h.slow
    (norm_pos_iff.mp (by rw [h.2.2.1]; norm_num))
  refine ⟨hv,fun u => ⟨fun hu => ?_,?_⟩⟩
  · let t := u.1 / v.1
    refine ⟨t,sub_eq_zero.mp ?_⟩
    by_contra he
    apply h.scalar_ne hp (hu.sub (h.slow.smul t)) he
    change u.1 - (u.1 / v.1) * v.1 = 0
    rw [div_mul_cancel₀ _ hv,sub_self]
  · rintro ⟨t,rfl⟩
    exact h.slow.smul t

theorem ae_unique_center {ν : ProbabilityMeasure Tagged}
    (hν : Ergodic (shift g) (ν : Measure Tagged)) (L : Set M) (dec : M → Ends)
    (F R : Derivs) (B : ℝ → ℝ) :
    ∀ᵐ p ∂(ν : Measure Tagged), p ∈ Marked g L dec F R B →
      ∃ v, Central g L dec F R B p v ∧ v.1 ≠ 0 ∧
        ∀ u, Slow dec F R p u ↔ ∃ t : ℝ, u = t • v := by
  filter_upwards [frequent_ae hν] with p hp hm
  obtain ⟨v,hv⟩ := hm
  exact ⟨v,hv,hv.unique_line (hp hv.1)⟩

#print axioms ae_unique_center

/-- The coordinate planes below are tests for expansion. They are not
asserted to be invariant subbundles. -/
theorem Central.plane_counts (h : Central g L dec F R B p v) :
    ∃ U S : Submodule ℝ Ends,
      Module.finrank ℝ U = 14 ∧ Module.finrank ℝ S = 13 ∧
      (∀ n : ℕ, p.2 n = true → ∀ u ∈ U, 2^n * ‖u‖ ≤ ‖F n (dec p.1) u‖) ∧
      (∀ n : ℕ, p.2 (-(n : ℤ)) = true → ∀ u ∈ S, 2^n * ‖u‖ ≤ ‖R n (dec p.1) u‖) := by
  let i := LinearMap.inr ℝ ℝ (Left × Right)
  let a := i.comp (LinearMap.inr ℝ Left Right)
  let b := i.comp (LinearMap.inl ℝ Left Right)
  have ha : Function.Injective a := LinearMap.inr_injective.comp LinearMap.inr_injective
  have hb : Function.Injective b := LinearMap.inr_injective.comp LinearMap.inl_injective
  refine ⟨a.range,b.range,?_,?_,?_,?_⟩
  · rw [LinearMap.finrank_range_of_inj ha]
    simp [Right,Angular.Y,Angular.Clock,Module.finrank_prod]
  · rw [LinearMap.finrank_range_of_inj hb]
    simp [Left,Angular.Y,Module.finrank_prod]
  · rintro n hn u ⟨q,rfl⟩
    exact ((h.2.2.2.1 n hn).2.1 _ (show Plus ((0,0,q) : Ends) by
      simp [Plus,Prod.norm_def])).2
  · rintro n hn u ⟨q,rfl⟩
    exact ((h.2.2.2.2 n hn).2.1 _ (show Minus ((0,q,0) : Ends) by
      simp [Minus,Prod.norm_def])).2

#print axioms Central.plane_counts
end Closing.Fold.Exponent

