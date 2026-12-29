module

public import ClosingVerification.FamilyBounds
public import Mathlib.Geometry.Manifold.PartitionOfUnity

@[expose] public section
/-! A single cutoff on the source of each local arrow. The nominal
formula is used unchanged off the cutoff, uniformly in the length. -/
noncomputable section
namespace Closing.Saddle
open Filter Set Topology Function Center
open scoped NNReal ContDiff
set_option maxHeartbeats 950000
variable {P E F : Type} [TopologicalSpace P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {p : P} {f : P → E → F}

structure Errors (g : E → F) (ε : ℝ≥0) : Prop where
  smooth : ContDiff ℝ 2 g
  value : ∀ x, ‖g x‖ ≤ ε
  first : ∀ x, ‖fderiv ℝ g x‖ ≤ ε
  second : ∀ x, ‖fderiv ℝ (fderiv ℝ g) x‖ ≤ ε

def errorAt (f : E → F) (x : E) := max ‖f x‖ (max ‖fderiv ℝ f x‖ ‖fderiv ℝ (fderiv ℝ f) x‖)

theorem zero_error {f : E → F} {x : E} (h : f =ᶠ[𝓝 x] 0) : errorAt f x = 0 := by
  have h₁ : fderiv ℝ f =ᶠ[𝓝 x] fderiv ℝ (0 : E → F) := h.fderiv
  have hz : fderiv ℝ (0 : E → F) = 0 := by ext; simp
  have ht : fderiv ℝ (0 : E → E →L[ℝ] F) = 0 := by ext; simp
  rw [errorAt,h.eq_of_nhds,h₁.eq_of_nhds,h₁.fderiv_eq,hz,ht]
  simp
  exact (@norm_zero (E →L[ℝ] E →L[ℝ] F) _).le

private theorem cnorm {X G : Type} [TopologicalSpace X] [NormedAddCommGroup G] {b : X}
    (u : X → G) (h : ContinuousAt u b) : ContinuousAt (fun z => ‖u z‖) b := h.norm

theorem compact_errors (hj : RegularAt p f) (hn : f p = 0)
    {K : Set E} (hk : IsCompact K) (hs : ∀ q, ∀ x ∉ K, f q x = 0) :
    ∃ ε : P → ℝ≥0, Tendsto (fun q => (ε q : ℝ)) (𝓝 p) (𝓝 0) ∧ ε p = 0 ∧
      ∀ᶠ q in 𝓝 p, Errors (f q) (ε q) := by
  have h (a : ℝ) (ha : 0 < a) : ∀ᶠ q in 𝓝 p, ContDiff ℝ 2 (f q) ∧ ∀ x, errorAt (f q) x < a := by
    let A := {z : P × E | ContDiffAt ℝ 2 (f z.1) z.2 ∧ errorAt (f z.1) z.2 < a}
    have hc : {p} ×ˢ K ⊆ interior A := by
      rintro ⟨q,x⟩ ⟨hx,_⟩
      change q = p at hx
      subst q
      apply mem_interior_iff_mem_nhds.mpr
      have j := hj x
      have ht : ContinuousAt (fun z : P × E => errorAt (f z.1) z.2) (p,x) :=
        j.value.norm.max (j.first.norm.max (cnorm (G := E →L[ℝ] E →L[ℝ] F)
          (fun z : P × E => fderiv ℝ (fderiv ℝ (f z.1)) z.2) j.second))
      have hu : errorAt (f p) x < a := by rw [zero_error (Eventually.of_forall (congrFun hn))]; exact ha
      exact j.smooth.and (ht.eventually (gt_mem_nhds hu))
    obtain ⟨U,V,ho,_,hu,hv,hc'⟩ := generalized_tube_lemma isCompact_singleton hk isOpen_interior hc
    filter_upwards [ho.mem_nhds (hu (mem_singleton p))] with q hq
    have hh (x : E) : ContDiffAt ℝ 2 (f q) x ∧ errorAt (f q) x < a := by
      by_cases hx : x ∈ K
      · exact interior_subset (hc' (show (q,x) ∈ U ×ˢ V from ⟨hq,hv hx⟩))
      · have hz : f q =ᶠ[𝓝 x] 0 := by
          filter_upwards [hk.isClosed.isOpen_compl.mem_nhds hx] with y hy
          exact hs q y hy
        rw [zero_error hz]
        exact ⟨contDiffAt_const.congr_of_eventuallyEq hz,ha⟩
    exact ⟨contDiff_iff_contDiffAt.mpr fun x => (hh x).1,fun x => (hh x).2⟩
  let ε := fun q => (⨆ x, errorAt (f q) x).toNNReal
  have he (a : ℝ) (ha : 0 < a) : ∀ᶠ q in 𝓝 p, (ε q : ℝ) ≤ a := by
    filter_upwards [h a ha] with q hq
    exact (Real.toNNReal_le_iff_le_coe.mpr (show (⨆ x, errorAt (f q) x) ≤ (⟨a,ha.le⟩ : ℝ≥0) from
      ciSup_le fun x => (hq.2 x).le) : ε q ≤ ⟨a,ha.le⟩)
  have ht : Tendsto (fun q => (ε q : ℝ)) (𝓝 p) (𝓝 0) := by
    apply tendsto_order.2
    refine ⟨fun x hx => Eventually.of_forall fun q => hx.trans_le (ε q).coe_nonneg,?_⟩
    intro x hx
    exact (he (x/2) (by linarith)).mono fun q hq => hq.trans_lt (by linarith)
  refine ⟨ε,ht,?_,?_⟩
  · have h0 : (ε p : ℝ) = 0 :=
      le_antisymm (le_of_forall_pos_le_add fun a ha => by simpa using (he a ha).self_of_nhds)
      (ε p).coe_nonneg
    exact_mod_cast h0
  · filter_upwards [h 1 zero_lt_one] with q hq
    have hb : BddAbove (range (errorAt (f q))) := ⟨1,by rintro _ ⟨x,rfl⟩; exact (hq.2 _).le⟩
    have he' (x : E) : errorAt (f q) x ≤ (ε q : ℝ) :=
      (le_ciSup hb x).trans (Real.le_coe_toNNReal _)
    exact ⟨hq.1,fun x => (le_max_left _ _).trans (he' x),
      fun x => (le_max_left _ _).trans ((le_max_right _ _).trans (he' x)),
      fun x => (le_max_right _ _).trans ((le_max_right _ _).trans (he' x))⟩

#print axioms compact_errors

theorem arrow_cut [FiniteDimensional ℝ E] {K U : Set E} (hK : IsCompact K)
    (ho : IsOpen U) (hv : Convex ℝ U) (hi : K ⊆ U) {T : E → F}
    (ht : ContDiff ℝ 2 T) (hj : ∀ x ∈ U, Joint f (p,x)) (hn : EqOn (f p) T U) :
    ∃ (R : P → E → F) (ε : P → ℝ≥0), RegularAt p R ∧ R p = 0 ∧
      Tendsto (fun q => (ε q : ℝ)) (𝓝 p) (𝓝 0) ∧ ε p = 0 ∧
      (∀ᶠ q in 𝓝 p, Errors (R q) (ε q)) ∧
      ∀ q, ∀ x ∈ K, T x + R q x = f q x := by
  rcases K.eq_empty_or_nonempty with h | ⟨a,ha⟩
  · have hr : RegularAt p (fun _ : P => (0 : E → F)) := RegularAt.const contDiff_const
    obtain ⟨ε,hε,h₀,hs⟩ := compact_errors hr rfl hK (fun _ _ _ => rfl)
    exact ⟨_,ε,hr,rfl,hε,h₀,hs,by simp [h]⟩
  obtain ⟨W,hW,hsub,hcl,hc⟩ := exists_open_between_and_isCompact_closure hK ho hi
  obtain ⟨χ,hχ,hr,hχs,hχk⟩ := exists_contDiff_support_eq_eq_one_iff (n := 2)
    hW hK.isClosed hsub
  let π := fun x => (1-χ x) • a + χ x • x
  have hp : ContDiff ℝ 2 π :=
    ((contDiff_const.sub hχ).smul contDiff_const).add (hχ.smul contDiff_id)
  have hzero (x : E) (hx : x ∉ W) : χ x = 0 :=
    notMem_support.mp (by rwa [hχs])
  have hm (x : E) : π x ∈ U := by
    by_cases hx : x ∈ W
    · have ht' := hr (mem_range_self x)
      exact hv (hi ha) (hcl (subset_closure hx)) (sub_nonneg.mpr ht'.2) ht'.1 (sub_add_cancel _ _)
    · simpa only [π,hzero x hx,sub_zero,one_smul,zero_smul,add_zero] using hi ha
  have hf : RegularAt p (fun q x => f q (π x)) := by
    intro x
    exact (Joint.const (P := P) (b := (p,x)) hp.contDiffAt).comp (hj _ (hm x))
  let R := fun q x => χ x • (f q (π x) - T (π x))
  have hc' : RegularAt p R := by
    have h' := (RegularAt.const hχ (p := p)).pair (hf.sub (RegularAt.const (ht.comp hp)))
    exact h'.post (g := fun w : ℝ × F => w.1 • w.2) (contDiff_fst.smul contDiff_snd)
  have hn' : R p = 0 := by
    funext x
    simp [R,hn (hm x)]
  obtain ⟨ε,hε,h₀,hs⟩ := compact_errors hc' hn' hc (by
    intro q x hx
    simp [R,hzero x (fun h => hx (subset_closure h))])
  refine ⟨R,ε,hc',hn',hε,h₀,hs,?_⟩
  intro q x hx
  simp [R,π,(hχk x).mp hx]

#print axioms arrow_cut
end Closing.Saddle
