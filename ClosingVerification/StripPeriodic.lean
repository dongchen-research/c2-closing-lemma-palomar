module

public import ClosingVerification.StripDomain

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [des : Closing.Design] [fig : Closing.OvalData]

/-! Periodic gate tests from the moving chart estimates, with the
unscaled switch extension chosen before the period and both lengths. -/
noncomputable section
open Filter Set Topology Function Metric
open scoped NNReal ContDiff Manifold
namespace Closing.StripPeriodic
open Angular Local Local.Escape Local.Escape.FilterData Mixed Center Global StripDomain
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 100000


section Gates
open StripGate StripOrbit
variable {Δ b R s σ l δ t ε : ℝ} {K : Set Concrete.V} {d : Switch.Data Δ}
    {a : Fold.Family d b R s σ l δ K} {p : Fold.Rect s} {C : Frame (nominal a p)}
    (c : Solution a p C)

/-- The gate now applies without any membership hypotheses in the
local inverse neighborhood. The strong tail bound and endpoint estimates
are stated directly at the actual periodic switch. -/
theorem periodic_gate (h : Tuned d b s t ε)
    (hP : Saddle.RegularAt (nominal a p) (fun g => ⇑(C.P g)))
    (β θ ratio : Global.Diff → ℝ) :
    ∀ᶠ g : Global.Diff in 𝓝 (nominal a p), b/2 ≤ β g → β g ≤ 1/16 → |ratio g-1| ≤ s^9 →
    ∀ (y : M), SwitchArrow a p g y →
    let P := C.P g (recover false y)
    let Q := C.Q g (recover true (g y))
    ∀ (i n m : ℕ) (v : Switch.Tail),
      c.good β θ ratio g i v →
      ‖Q.1.2.2.2‖ + 2*‖P.2‖ ≤ s^9*((-β g)^(i+1))^2 →
      ∀ (k : ℕ), i+1 ≤ k → k ≤ i+1+1 → k ≤ n → k ≤ m →
      ∀ (γ A B T V : ℝ), 0 < γ → γ ≤ 1/16 → ratio g = γ/β g →
      0 < A → 0 < B → Endpoints (β g) γ A B ε n m k P Q T V →
      GateData d t (s^4) (n,m) k (1-T/(β g/A)^k) (V/(β g/B)^k) := by
  obtain ⟨e,w,r,_,hD,hw,hJ,he⟩ := switch_domain a p C hP c
  filter_upwards [he,h.residual w hD] with g hg hf
  intro hβ hβ' hratio y hy P Q i n m v hgood htail k hi hk hkn hkm γ A B T V
    hγ hγ' he hA hB hend
  obtain ⟨z,hz,hq,_,hK,hf'⟩ := hg.2 y hy
  change prep z = P at hz
  have hz' : Q = C.read g z := hq.symm
  have hb₀ : 0 < b := a.rate ▸ a.r.hb
  have hb₂ : 0 < b/2 := by positivity
  have hβ₀ := hb₂.trans_le hβ
  have hε : 0 ≤ ε := le_trans (pow_nonneg h.pos.le 5) h.observed
  have ht : 0 ≤ t*s^4 := (by positivity : 0 ≤ 5*ε).trans h.clock
  obtain ⟨hrad,hshift⟩ := extend_shifts c β θ ratio hβ₀ hratio h.size
    hgood hi hk h.radial h.observed (h.next.trans (mul_le_mul_of_nonneg_right hβ hε))
  rw [he] at hrad
  have hnz (j : ℕ) : (-β g)^j ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr hβ₀.ne')
  obtain ⟨x,hx⟩ := scaled_input (hnz k) (c.recentered.shift g) (mixedInput C g (s^4) z)
  have hphys : (C.replace g z).1 =
      Local.physical (s^4) (axis (c.recentered.shift g) + (-β g)^k • Sample.inputs x) := by
    rw [← hx]
    exact (Local.physical_inverse (by linarith [a.scale.shift]) _).symm
  obtain ⟨h₁,h₂,h₃⟩ := mixed_components hz.symm hz' hphys
  refine gate_of_switch hβ₀ hβ' hγ hγ' hA hB hkn hkm h.small h.clock h.scalar
    hrad hshift hend h₁ h₂ h₃ ?_
  let j := k - (i+1)
  let α := (-β g)^j
  have hj : j ≤ 1 := by unfold j; omega
  have hα : b/2 ≤ |α| ∧ |α| ≤ 1 := by
    unfold α
    rw [abs_pow,abs_neg,abs_of_pos hβ₀]
    rcases (show j = 0 ∨ j = 1 by omega) with h₀|h₀
    · rw [h₀,pow_zero]; constructor <;> linarith
    · rw [h₀,pow_one]; exact ⟨hβ,by linarith⟩
  apply move_scale ht hb₂ hα.1 hα.2
  have hinput : w.input g ((-β g)^(i+1)) (α • x) = mixedInput C g (s^4) z := by
    rw [hx,Center.Result.input,hw]
    unfold α
    rw [← scaled_input_add, show i+1+j = k by unfold j; omega]
  refine hf _ _ (hnz (i+1)) (by rw [hinput]; exact hK) ?_

  have h₄ : ‖e.scalar g (mixedInput C g (s^4) z)‖ ≤ s^9*((-β g)^(i+1))^2 := by
    rw [hz'] at htail
    rw [← hz] at htail
    exact hf'.trans htail
  obtain ⟨hμ,hj⟩ := c.coefficients β θ ratio hgood
  let H := (-β g)^(i+1)
  have h₅ : ‖(H^2)⁻¹ • e.scalar g (mixedInput C g (s^4) z)‖ ≤ s^9 := by
    have hp : 0 < H^2 := sq_pos_of_ne_zero (hnz (i+1))
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp),inv_mul_le_iff₀ hp,mul_comm]
    exact h₄
  unfold Center.Result.Fits
  rw [hinput,hg.1,hJ]
  exact ⟨(add_le_add h₅ hμ).trans_eq (by ring),
    hj.trans (by linarith [pow_pos h.pos 9])⟩

#print axioms periodic_gate
end Gates


section Tails
open Mixed.Frame
variable {Δ b R s σ l δ : ℝ} {K : Set Concrete.V} {d : Switch.Data Δ}
    (a : Fold.Family d b R s σ l δ K) (p : Fold.Rect s) (C : Frame (nominal a p))

/-- The remaining strong-tail hypothesis of periodic_gate follows
from the same one-step hypotheses as Mixed.Solution.all_depths. -/
theorem tail_bound (β : Global.Diff → ℝ)
    {L U : Set Model} (hL : IsCompact L) (hU : IsCompact U)
    (hiL : L ⊆ inner (form a p) R 1) (hiU : U ⊆ inner (form a p) R 3)
    (hcL : Convex ℝ L) (hcQ : Convex ℝ ((form a p).step 3 '' U))
    (hP : ∀ x, Joint (fun g x => C.P g x) (nominal a p,x))
    (hQ : ∀ x, Joint (fun g x => (C.Q g).symm x) (nominal a p,x))
    {lam D : ℝ} (hl : a.r.lam < lam) (hu : lam ≤ 1) (hd : 0 ≤ D)
    (hr : lam ≤ (b/2)^2) (hb : D * lam ≤ s^9/3 * (b/2)^2) :
    ∀ᶠ g : Global.Diff in 𝓝 (nominal a p), b/2 ≤ β g → C.Planes g L ((form a p).step 3 '' U) →
    ∀ (i n m : ℕ), i+1 ≤ n → i+1 ≤ m → ∀ P Q,
      stay (C.P g) g false L n P →
      stay (C.Q g) (reverseDiff g) true ((form a p).step 3 '' U) m Q →
      ‖(P 0).2‖ ≤ D → ‖(Q 0).1.2.2.2‖ ≤ D →
      ‖(Q m).1.2.2.2‖ + 2*‖(P n).2‖ ≤ s^9*((-β g)^(i+1))^2 := by
  filter_upwards [Frame.strong_derivative a p C hL hU hiL hiU hP hQ hl] with g hj
  intro hg hp i n m hn hm P Q h₁ h₂ hi hj₀
  have hpos := (a.r.hl.trans hl).le
  have hb₀ : 0 < b := a.rate ▸ a.r.hb
  have hs₀ := a.scale.pos
  have hsq : (b/2)^2 ≤ (β g)^2 := by nlinarith
  have ht (j : ℕ) (hj : i+1 ≤ j) : D*lam^j ≤ s^9/3*((-β g)^(i+1))^2 :=
    Solution.strong_power hpos hu (hr.trans hsq) hd
      (hb.trans (mul_le_mul_of_nonneg_left hsq (by positivity))) hj
  have h₃ : ‖(P n).2‖ ≤ D*lam^n := by
    apply Frame.decay hcL (C.strongP g) Prod.snd dropP distP hp.1 hpos hj.1 P _ hi
    intro j h
    refine ⟨(h₁ j h).1,?_⟩
    rw [(h₁ j h).2]
    rfl
  have h₄ : ‖(Q m).1.2.2.2‖ ≤ D*lam^m := by
    apply Frame.decay hcQ (C.strongQ g) (fun y => y.1.2.2.2) dropQ distQ hp.2
      hpos hj.2 Q _ hj₀
    intro j h
    refine ⟨(h₂ j h).1,?_⟩
    rw [(h₂ j h).2]
    rfl
  linarith only [h₃,h₄,ht n hn,ht m hm]

#print axioms tail_bound
end Tails


section Pieces
open Filtration Carry StripOrbit Mixed.Frame

variable {Δ b R s σ l δ : ℝ} {K : Set Concrete.V} {d : Switch.Data Δ}
    {a : Fold.Family d b R s σ l δ K} {p : Fold.Rect s} {C : Frame (nominal a p)}
    {g : Global.Diff} {x root : M} {v : Visit} {i : ℕ} {vs : List Visit}

def atSwitch (g : Global.Diff) (x : M) (v : Visit) := g^[v.1+1] x

def pPath {f : Global.Diff} (C : Frame f) (g : Global.Diff) (x : M) (j : ℕ) :=
  C.P g (recover false (g^[j+1] x))

def qPath {f : Global.Diff} (C : Frame f) (g : Global.Diff) (x : M) (v : Visit) (j : ℕ) :=
  C.Q g (recover true (g^[duration v-j] x))

theorem q_terminal : qPath C g x v v.2 = C.Q g (recover true (g (atSwitch g x v))) := by
  rw [qPath,duration,Nat.add_sub_cancel,atSwitch,iterate_succ_apply']

theorem elapsed_positive (ho : OrbitList (g : M → M) (a.member p).regions root vs) :
    0 < elapsed vs := by
  have h := ho.nonempty
  cases vs with
  | nil => simp at h
  | cons v vs => rw [elapsed,duration]; omega

theorem on_switch (hx : root ∈ (a.member p).regions.O)
    (ho : OrbitList (g : M → M) (a.member p).regions root vs)
    (hv : Retained (g : M → M) (a.member p).regions i root x v) :
    SwitchArrow a p g (atSwitch g x v) := by
  obtain ⟨⟨h,_⟩,_,j,hj⟩ := hv
  refine ⟨root,hx,elapsed vs,elapsed_positive ho,ho.closed,v.1+1+j,
    by rw [iterate_add_apply,hj]; rfl,h.p _ le_rfl,?_⟩
  have ht := h.q 0 (Nat.zero_le _)
  unfold atSwitch
  rw [← iterate_succ_apply' (g : M → M) (v.1+1) x]
  exact ht

/-- Chart membership and exact update along the two saddle arrows.
Only the endpoint of a Q arrow is used in the reversed chart. -/
def Arrows {f : Global.Diff} (C : Frame f) (g : Global.Diff)
    (D : Regions M) (root : M) (L V : Set Model) (R : ℝ) : Prop :=
  ∀ i : ℕ, let x := g^[i] root
  (D.side x = false → D.side (g x) = false →
    chart false (recover false x) = x ∧ C.P g (recover false x) ∈ L) ∧
  (D.side x = true → D.side (g x) = true →
    chart true (recover true (g x)) = g x ∧ C.Q g (recover true (g x)) ∈ V) ∧
  (D.side x = true → D.side (g x) = false →
    ‖(C.Q g (recover true x)).1.2.2.2‖ ≤ R)

theorem stays {L V : Set Model} {D : Regions M}
    (h : Arrows C g D root L V R)
    (hv : Retained (g : M → M) D i root x v) :
    stay (C.P g) g false L v.1 (pPath C g x) ∧
    stay (C.Q g) (reverseDiff g) true V v.2 (qPath C g x v) ∧
    ‖(qPath C g x v 0).1.2.2.2‖ ≤ R := by
  obtain ⟨⟨hp,_⟩,_,n,hn⟩ := hv
  have hu : Arrows C g D x L V R := by
    intro j
    have hh := h (j+n)
    rw [iterate_add_apply,hn] at hh
    exact hh
  refine ⟨?_,?_,?_⟩
  · intro j hj
    have ht := hp.p (j+1) hj
    rw [iterate_succ_apply'] at ht
    obtain ⟨he,hl⟩ := (hu (j+1)).1 (hp.p j (by omega)) ht
    refine ⟨hl,?_⟩
    change chart false (recover false (g^[j+1] x)) = _ at he
    simp only [pPath,Equiv.symm_apply_apply,localMap,comp_apply,he]
    rw [iterate_succ_apply' _ (j+1)]
  · intro j hj
    let k := duration v - (j+1)
    have heq : k+1 = duration v-j := by unfold k duration; omega
    have hh : D.side (g^[k] x) = true := by
      have hi : k = v.1+2+(v.2-(j+1)) := by unfold k duration; omega
      rw [hi]; exact hp.q _ (by omega)
    have ht : D.side (g (g^[k] x)) = true := by
      have hi : k.succ = v.1+2+(v.2-j) := by unfold k duration; omega
      rw [← iterate_succ_apply' (g : M → M) k x,hi]; exact hp.q _ (by omega)
    obtain ⟨he,hv'⟩ := (hu k).2.1 hh ht
    have hf : g^[duration v-j] x = g (g^[k] x) := by rw [← heq,iterate_succ_apply']
    refine ⟨by rw [qPath,hf]; exact hv',?_⟩
    change chart true (recover true (g (g^[k] x))) = _ at he
    simp only [qPath,hf,Equiv.symm_apply_apply,localMap,comp_apply,he]
    change C.Q g (recover true (g^[k] x)) =
      C.Q g (recover true (g.homeo.symm (g.homeo (g^[k] x))))
    rw [Homeomorph.symm_apply_apply]
  · exact (hu (duration v)).2.2 hp.finish.1 hp.finish.2

#print axioms on_switch
#print axioms stays
end Pieces


section Windows
open Mixed.Frame

theorem enlarge {K U : Set Model} (hk : IsCompact K) (hv : Convex ℝ K)
    (ho : IsOpen U) (hu : Convex ℝ U) (hi : K ⊆ U)
    (drop : Model → Model) (hfix : ∀ x, drop (drop x) = drop x)
    (hdrop : ∀ x ∈ U, drop x ∈ U)
    (hmix : ∀ x y : Model, ∀ a b : ℝ,
      drop (a • x + b • y) = a • drop x + b • drop y) :
    ∃ L, IsCompact L ∧ Convex ℝ L ∧ K ⊆ interior L ∧ L ⊆ U ∧ ∀ x ∈ L, drop x ∈ L := by
  obtain ⟨T,ht,hs⟩ :=
    hv.exists_subset_interior_convexHull_finset_of_isCompact hk (ho.mem_nhdsSet.mpr hi)
  let A := (T : Set Model) ∪ drop '' (T : Set Model)
  have hfin : A.Finite := T.finite_toSet.union (T.finite_toSet.image _)
  have h₁ : (T : Set Model) ⊆ U := (subset_convexHull ℝ _).trans hs
  have h₂ : A ⊆ U := union_subset h₁ (image_subset_iff.mpr fun x hx => hdrop x (h₁ hx))
  let L := convexHull ℝ A
  have hL : Convex ℝ L := convex_convexHull _ _
  refine ⟨L,hfin.isCompact_convexHull ℝ,hL,
    ht.trans (interior_mono (convexHull_mono subset_union_left)),convexHull_min h₂ hu,?_⟩
  have hc : Convex ℝ (drop ⁻¹' L) := by
    intro x hx y hy a b ha hb hab
    change drop (a • x + b • y) ∈ L
    rw [hmix]; exact hL hx hy ha hb hab
  have ha : A ⊆ drop ⁻¹' L := by
    rintro x (h|⟨z,hz,rfl⟩)
    · exact subset_convexHull ℝ A (Or.inr (mem_image_of_mem _ h))
    · change drop (drop z) ∈ L
      rw [hfix]
      exact subset_convexHull ℝ A (Or.inr (mem_image_of_mem _ hz))
  exact fun _ hx => convexHull_min ha hc hx

theorem dropP_inner (f : Formulas) (R : ℝ) (x : Model) (hx : x ∈ inner f R 1) :
    dropP x ∈ inner f R 1 := by
  refine ⟨hx.1,hx.2.1,?_⟩
  have h := hx.2.2
  change ‖(x.1.2.2,(0 : Angular.Y))‖ < R
  rw [Prod.norm_def,norm_zero,max_eq_left (norm_nonneg _)]
  exact (norm_fst_le (x.1.2.2,x.2)).trans_lt h

theorem dropQ_inner (f : Formulas) (R : ℝ) (x : Model) (hx : x ∈ inner f R 3) :
    dropQ x ∈ inner f R 3 := by
  refine ⟨hx.1,hx.2.1,?_⟩
  have h := hx.2.2
  simp only [dropQ,Prod.norm_def,max_lt_iff,norm_zero] at h ⊢
  exact ⟨⟨h.1.1,(norm_nonneg _).trans_lt h.1.2⟩,h.2⟩

theorem q_mix (f : Formulas) (x y : Model) (a b : ℝ) :
    (f.step 3) (a • x + b • y) = a • f.step 3 x + b • f.step 3 y := by
  have hf (v w : Angular.Y) : Local.flip (a • v + b • w) =
      a • Local.flip v + b • Local.flip w := by
    funext i
    cases i using Fin.cases with
    | zero => simp [Local.flip]; ring
    | succ j => simp [Local.flip,Local.tail]
  have hr (v w : Clock) : rot (a • v + b • w) = a • rot v + b • rot w := by
    funext i
    fin_cases i <;> simp [rot] <;> ring
  change f.rates.Q (a • x + b • y) = a • f.rates.Q x + b • f.rates.Q y
  simp only [Rates.Q,Prod.smul_fst,Prod.smul_snd,Prod.fst_add,Prod.snd_add,hf,hr,
    Prod.smul_mk,Prod.mk_add_mk,smul_add,smul_smul,smul_eq_mul]
  congr 1
  · congr 1
    · ring
    · congr 1
      · rw [mul_comm _ a,mul_comm _ b]
      · congr 1
        · ring
        · rw [mul_comm _ a,mul_comm _ b]
  · rw [mul_comm _ a,mul_comm _ b]

theorem q_convex (f : Formulas) {U : Set Model} (hu : Convex ℝ U) :
    Convex ℝ (f.step 3 '' U) := by
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ a b ha hb hab
  exact ⟨_,hu hx hy ha hb hab,q_mix f x y a b⟩

theorem q_drop (f : Formulas) (x : Model) : dropQ (f.step 3 x) = f.step 3 (dropQ x) := by
  change dropQ (f.rates.Q x) = f.rates.Q (dropQ x)
  simp [dropQ,Rates.Q]

def Invariant {f : Global.Diff} (C : Frame f) (g : Global.Diff) (L V : Set Model) : Prop :=
  (∀ x ∈ L, x.2 = 0 → C.strongP g x = 0) ∧
  (∀ x ∈ V, x.1.2.2.2 = 0 → C.strongQ g x = 0)

structure Windows (f : Formulas) (R : ℝ) where
  L : Set Model
  U : Set Model
  hp : IsCompact L
  hq : IsCompact U
  ip : L ⊆ inner f R 1
  iq : U ⊆ inner f R 3
  cp : Convex ℝ L
  cq : Convex ℝ U
  dp : ∀ x ∈ L, dropP x ∈ L
  dq : ∀ x ∈ U, dropQ x ∈ U

theorem Windows.planes {f : Formulas} {R : ℝ} (w : Windows f R)
    {m : Global.Diff} {C : Frame m} {g : Global.Diff}
    (h : Invariant C g w.L (f.step 3 '' w.U)) : C.Planes g w.L (f.step 3 '' w.U) := by
  refine ⟨fun x hx => ⟨w.dp x hx,h.1 _ (w.dp x hx) rfl⟩,?_⟩
  rintro _ ⟨x,hx,rfl⟩
  have hu : dropQ (f.step 3 x) ∈ f.step 3 '' w.U := ⟨_,w.dq x hx,(q_drop f x).symm⟩
  exact ⟨hu,h.2 _ hu rfl⟩

#print axioms enlarge
#print axioms q_convex
#print axioms Windows.planes
end Windows


section Actual
open Filtration StripOrbit Mixed.Frame
variable {Δ b R s σ l δ : ℝ} {K : Set Concrete.V} {d : Switch.Data Δ}
    (a : Fold.Family d b R s σ l δ K) (p : Fold.Rect s)

private theorem frame_interior {m : Global.Diff} {T : Global.Diff → Model ≃ Model}
    (h : Saddle.RegularAt m (fun g => ⇑(T g))) (hi : T m = Equiv.refl _)
    {S L : Set Model} (hs : IsCompact S) (ho : IsOpen L) (hh : S ⊆ L) :
    ∀ᶠ g : Global.Diff in 𝓝 m, ∀ x ∈ S, T g x ∈ L := by
  apply hs.eventually_forall_of_forall_eventually
  intro x hx
  exact (h x).value (ho.mem_nhds (by change T m x ∈ L; rw [hi]; exact hh hx))

/-- Enlarge the nominal periodic windows before moving the frame.
They stay in the physical chart also after setting a fast variable to
zero. At the mark the Q fast coordinate is bounded by the fiber box. -/
theorem moving_windows :
    ∃ w : Windows (form a p) R, ∀ C : Frame (nominal a p),
      Saddle.RegularAt (nominal a p) (fun g => ⇑(C.P g)) →
      ∀ᶠ g : Global.Diff in 𝓝 (nominal a p), ∀ root ∈ (a.member p).regions.O, ∀ vs,
        OrbitList (g : M → M) (a.member p).regions root vs →
        Arrows C g (a.member p).regions root w.L ((form a p).step 3 '' w.U) R := by
  obtain ⟨A,hA,cv,hi,hw⟩ := (a.member p).periodic_windows a.base
    (zero_lt_one.trans_le a.radius)
  obtain ⟨L,hL,cL,hm,iL,dL⟩ := enlarge (hA 1) (cv 1) (inner_open _ _ _)
    (inner_convex _ _ _) (hi 1) dropP (fun _ => rfl) (dropP_inner _ _) (by
      intro x y r t; simp [dropP])
  obtain ⟨U,hU,cU,hn,iU,dU⟩ := enlarge (hA 3) (cv 3) (inner_open _ _ _)
    (inner_convex _ _ _) (hi 3) dropQ (fun _ => rfl) (dropQ_inner _ _) (by
      intro x y r t; simp [dropQ])
  let w : Windows (form a p) R := ⟨L,U,hL,hU,iL,iU,cL,cU,dL,dU⟩
  refine ⟨w,?_⟩
  intro C hP
  have h₁ := frame_interior (T := C.P) hP C.P_id (hA 1) isOpen_interior hm
  have h₂ := frame_interior (T := C.Q) C.Q_reg C.Q_id
    ((hA 3).image ((form a p).step 3).continuous)
    (((form a p).step 3).toHomeomorph.isOpenMap (interior U) isOpen_interior)
    (image_mono hn)
  have h₃ := frame_interior (T := C.Q) C.Q_reg C.Q_id (hA 0)
    (inner_open _ _ _) (hi 0)
  filter_upwards [hw,h₁,h₂,h₃] with g hg hp hq hm₀ root hx vs ho i
  have he (j : Fin 4) := hg root hx (elapsed vs) (elapsed_positive ho) ho.closed i j
  refine ⟨?_,?_,?_⟩
  · intro hs ht
    obtain ⟨x,hx',hz⟩ := (he 1 hs ht).1
    change chart false x = g^[i] root at hz
    change chart false (recover false (g^[i] root)) = _ ∧ C.P g (recover false (g^[i] root)) ∈ L
    rw [← hz,recover_chart]
    exact ⟨rfl,interior_subset (hp x (interior_subset hx'))⟩
  · intro hs ht
    obtain ⟨x,hx',hz⟩ := (he 3 hs ht).2
    change chart true x = g (g^[i] root) at hz
    change chart true (recover true (g (g^[i] root))) = _ ∧
      C.Q g (recover true (g (g^[i] root))) ∈ (form a p).step 3 '' U
    rw [← hz,recover_chart]
    exact ⟨rfl,image_mono interior_subset (hq x (image_mono interior_subset hx'))⟩
  · intro hs ht
    obtain ⟨x,hx',hz⟩ := (he 0 hs ht).1
    change chart true x = g^[i] root at hz
    change ‖(C.Q g (recover true (g^[i] root))).1.2.2.2‖ ≤ R
    rw [← hz,recover_chart]
    have hu := (hm₀ x (interior_subset hx')).2.2
    simp only [Prod.norm_def,max_lt_iff] at hu
    exact hu.1.2.le

#print axioms moving_windows
end Actual


section Estimates
open Filtration Carry StripGate StripOrbit Mixed.Frame
variable {Δ b R s σ l δ t ε : ℝ} {K : Set Concrete.V} {d : Switch.Data Δ}
    (a : Fold.Family d b R s σ l δ K) (p : Fold.Rect s)

def readings {f : Global.Diff} (C : Frame f) (g : Global.Diff) : Filtration.Readings M where
  Y x := (C.P g (recover false x)).1.1
  L x := ‖(C.P g (recover false x)).2‖
  Z x := ‖zRead (C.Q g (recover true x)).1.2.1‖
  W x := ‖(C.Q g (recover true x)).1.2.2.2‖
  t x := (C.P g (recover false x)).1.2.2.1
  v x := (C.Q g (recover true x)).1.2.2.1

/-- The remaining scalar inequalities before division by a small power.
For the deeper visit, the two physical terminal scalars need only be
bounded at the common depth i+3. -/
def AtEnds {f : Global.Diff} (C : Frame f) (g : Global.Diff)
    (β γ A B ε : ℝ) (i : ℕ) (x : M) (v : Visit) : Prop :=
  let P := pPath C g x v.1
  let Q := qPath C g x v v.2
  let T := (pPath C g x 0).1.2.2.1
  let V := (qPath C g x v 0).1.2.2.1
  (∀ k, i+1 ≤ k → k ≤ i+1+1 → k ≤ v.1 → k ≤ v.2 → high k v = false →
    Endpoints β γ A B ε v.1 v.2 k P Q T V) ∧
  (high (i+1+1) v = true → ∃ D : ℝ,
    |(-A)^v.1*T-P.1.2.2.1| ≤ β^(i+1+1+1)*ε ∧ |P.1.2.2.1| ≤ D*β^(i+1+1+1) ∧
    |(-B)^v.2*V-Q.1.2.2.1| ≤ β^(i+1+1+1)*ε ∧ |Q.1.2.2.1| ≤ D*β^(i+1+1+1) ∧
    (β/A)*(D+ε) ≤ 1/128 ∧ (β/B)*(D+ε) ≤ 1/128)

theorem retained_estimates (h : Tuned d b s t ε)
    {lam : ℝ} (hl : a.r.lam < lam) (hu : lam ≤ 1)
    (hr : lam ≤ (b/2)^2) (hb : R * lam ≤ s^9/3 * (b/2)^2) :
    ∃ w : Windows (form a p) R, ∀ (C : Frame (nominal a p)) (c : Solution a p C),
      Saddle.RegularAt (nominal a p) (fun g => ⇑(C.P g)) →
      Saddle.RegularAt (nominal a p) (fun g => ⇑(C.Q g).symm) →
      ∀ (β θ ratio : Global.Diff → ℝ), ∀ᶠ g : Global.Diff in 𝓝 (nominal a p),
      Invariant C g w.L ((form a p).step 3 '' w.U) →
      b/2 ≤ β g → β g ≤ 1/16 → |ratio g-1| ≤ s^9 →
      ∀ (γ A B : ℝ), 0 < γ → γ ≤ 1/16 → ratio g = γ/β g → 1 ≤ A → 1 ≤ B →
      ∀ root ∈ (a.member p).regions.O, ∀ vs,
      OrbitList (g : M → M) (a.member p).regions root vs →
      ∀ i : ℕ, c.good β θ ratio g i 0 → ∀ x v,
      Retained (g : M → M) (a.member p).regions i root x v →
      AtEnds C g (β g) γ A B ε i x v →
      StripOrbit.Estimates d (g : M → M) (readings C g) t (s^4) (β g/A) (β g/B) (i+1) x v := by
  obtain ⟨w,hw⟩ := moving_windows a p
  refine ⟨w,?_⟩
  intro C c hP hQ β θ ratio
  have ht := tail_bound a p C β w.hp w.hq w.ip w.iq w.cp (q_convex _ w.cq)
    hP hQ hl hu (zero_le_one.trans a.radius) hr hb
  filter_upwards [hw C hP,ht,periodic_gate c h hP β θ ratio] with g hg htail hgate
  intro hv hβ hβ' hratio γ A B hγ hγ' hrat hA hB root hx vs ho i hi x v hret hend
  have hb₀ : 0 < b := a.rate ▸ a.r.hb
  have hb' : 0 < β g := lt_of_lt_of_le (by positivity) hβ
  have hh := hret.2.1
  simp only [high,decide_eq_true_eq] at hh
  obtain ⟨hp,hq,hQ₀⟩ := stays (hg root hx vs ho) hret
  have hP₀ : ‖(pPath C g x 0).2‖ ≤ R := by
    have hu' := (w.ip (hp 0 (by omega)).1).2.2
    exact (norm_snd_le ((pPath C g x 0).1.2.2,(pPath C g x 0).2)).trans hu'.le
  have hstrong := htail hβ (w.planes hv) i v.1 v.2 (by omega) (by omega) _ _ hp hq hP₀ hQ₀
  rw [q_terminal] at hstrong
  have htest := hgate hβ hβ' hratio (atSwitch g x v) (on_switch hx ho hret)
    i v.1 v.2 0 hi hstrong
  refine ⟨?_,?_⟩
  · intro k hk hk' hn hm hf
    have hE := hend.1 k hk hk' hn hm hf
    rw [q_terminal] at hE
    exact htest k hk hk' hn hm γ A B _ _ hγ hγ' hrat
      (zero_lt_one.trans_le hA) (zero_lt_one.trans_le hB) hE
  · intro hz
    obtain ⟨D,h₁,h₂,h₃,h₄,h₅,h₆⟩ := hend.2 hz
    simp only [high,decide_eq_true_eq] at hz
    exact ⟨deep_bound hA hb' (by omega) h₁ h₂ h₅,deep_bound hB hb' (by omega) h₃ h₄ h₆⟩

#print axioms retained_estimates
end Estimates


section Agreement
/-- The cutoffs can be fixed before constructing either frame. They
only have to agree with the physical arrows on slightly larger compact
windows. The actual derivative estimates are then valid on the original
windows at every visit. -/
theorem Windows.guards {f : Formulas} {R : ℝ} (w : Windows f R) :
    ∃ A B : Set Model, IsCompact A ∧ IsCompact B ∧
      A ⊆ inner f R 1 ∧ B ⊆ inner f R 3 ∧
      ∀ (m : Global.Diff) (C : Frame m),
        Saddle.RegularAt m (fun g => ⇑(C.Q g).symm) →
        ∀ᶠ g in 𝓝 m, ∀ F G : Model → Model,
          (∀ x ∈ A, F x = localMap false false g x) →
          (∀ x ∈ f.step 3 '' B, G x = localMap true true (reverseDiff g) x) →
          (∀ x : Model, x.2 = 0 → (C.P g (F ((C.P g).symm x))).2 = 0) →
          (∀ x : Model, x.1.2.2.2 = 0 → (C.Q g (G ((C.Q g).symm x))).1.2.2.2 = 0) →
          Invariant C g w.L (f.step 3 '' w.U) := by
  obtain ⟨A,ho,hi,hc,hk⟩ := exists_open_between_and_isCompact_closure w.hp
    (inner_open _ _ _) w.ip
  obtain ⟨B,ho',hi',hc',hk'⟩ := exists_open_between_and_isCompact_closure w.hq
    (inner_open _ _ _) w.iq
  refine ⟨closure A,closure B,hk,hk',hc,hc',?_⟩
  intro m C hQ
  have h₁ := frame_interior (T := fun g => (C.P g).symm) C.P_reg
    (by rw [C.P_id]; rfl) w.hp ho hi
  have h₂ := frame_interior (T := fun g => (C.Q g).symm) hQ
    (by rw [C.Q_id]; rfl) (w.hq.image (f.step 3).continuous)
    ((f.step 3).toHomeomorph.isOpenMap B ho') (image_mono hi')
  filter_upwards [h₁,h₂] with g hp hq F G he he' hf hg
  constructor
  · intro x hx hz
    have h := hf x hz
    rw [he _ (subset_closure (hp x hx))] at h
    exact h
  · intro x hx hz
    have h := hg x hz
    rw [he' _ (image_mono subset_closure (hq x hx))] at h
    exact h

#print axioms Windows.guards
end Agreement

end Closing.StripPeriodic
