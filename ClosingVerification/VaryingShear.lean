module

public import ClosingVerification.SaddleShear
public import ClosingVerification.SaddleCoordinates

@[expose] public section
/-! A shear varying continuously at the unperturbed diagonal map. -/
noncomputable section
namespace Closing.Saddle.GraphGrowth
open Filter Topology ContinuousLinearMap
set_option maxHeartbeats 1450000
variable {P : Type} [TopologicalSpace P] {p : P}
    {Y L T Z : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [NormedAddCommGroup T] [NormedSpace ℝ T]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]

theorem shear_coordinates {φ : P → L →L[ℝ] Y} (hp : φ p = 0) (hφ : ContinuousAt φ p) :
    Coordinates p (fun q => (shear (T := T) (Z := Z) (φ q)).toEquiv) := by
  let i : Space Y L T Z → Y := fun x => x.1.1
  let j : Space Y L T Z → L := fun x => x.1.2
  have hi : RegularAt p (fun _ => i) := RegularAt.const (by unfold i; fun_prop)
  have hj : RegularAt p (fun _ => j) := RegularAt.const (by unfold j; fun_prop)
  have hu : RegularAt p (fun _ => @Prod.snd (Y × L) (T × Z)) := RegularAt.const contDiff_snd
  have hv := (RegularAt.linear hφ).comp hj
  refine ⟨?_,((hi.sub hv).pair hj).pair hu,((hi.add hv).pair hj).pair hu⟩
  ext x <;> simp [shear,hp]

theorem varying_shear [CompleteSpace Y] {B : P → Y →L[ℝ] Y}
    {C : P → L →L[ℝ] Y} {D : P → L →L[ℝ] L}
    (hB : ContinuousAt B p) (hC : ContinuousAt C p) (hD : ContinuousAt D p)
    (hi : (B p).IsInvertible) (hz : C p = 0)
    (hb : ‖(B p).inverse‖ * ‖D p‖ < 1) :
    ∃ φ : P → L →L[ℝ] Y, φ p = 0 ∧ ContinuousAt φ p ∧
      ∀ᶠ q in 𝓝 p, ∀ l, B q (φ q l) + C q l = φ q (D q l) := by
  have hc : ContinuousAt (fun q => (B q).inverse) p :=
    (show ContDiffAt ℝ 1 ContinuousLinearMap.inverse (B p) from
      hi.contDiffAt_map_inverse).continuousAt.comp hB
  let r := fun q => ‖(B q).inverse‖ * ‖C q‖ / (1 - ‖(B q).inverse‖ * ‖D q‖)
  have hr : ContinuousAt r p := (hc.norm.mul hC.norm).div
    (continuousAt_const.sub (hc.norm.mul hD.norm)) (sub_pos.mpr hb).ne'
  have hs : r p = 0 := by simp [r,hz]
  have hw : ∀ᶠ q in 𝓝 p, ∃ φ : L →L[ℝ] Y, ‖φ‖ ≤ r q ∧
      ∀ l, B q (φ l) + C q l = φ (D q l) := by
    filter_upwards [hB.eventually hi.eventually_nhds,
      (hc.norm.mul hD.norm).eventually (gt_mem_nhds hb)] with q hq ht
    obtain ⟨A,hA⟩ := hq
    change ‖(B q).inverse‖ * ‖D q‖ < 1 at ht
    rw [← hA] at ht
    obtain ⟨φ,hφ,hb'⟩ := sylvester A (C q) (D q) (by simpa using ht)
    refine ⟨φ,?_,?_⟩
    · unfold r; rw [← hA]; simpa using hb'
    · rw [← hA]; exact hφ
  classical
  obtain ⟨W,hW,h⟩ := eventually_iff_exists_mem.mp hw
  let φ := fun q => if hq : q ∈ W then (h q hq).choose else 0
  have he : ∀ᶠ q in 𝓝 p, ‖φ q‖ ≤ r q ∧
      ∀ l, B q (φ q l) + C q l = φ q (D q l) := by
    filter_upwards [hW] with q hq
    simp only [φ,dite_eq_left hq]
    exact (h q hq).choose_spec
  have h₀ : φ p = 0 := norm_le_zero_iff.mp (he.self_of_nhds.1.trans hs.le)
  refine ⟨φ,h₀,?_,he.mono fun _ hq => hq.2⟩
  change Tendsto φ (𝓝 p) (𝓝 (φ p))
  rw [h₀]
  exact squeeze_zero_norm' (he.mono fun _ hq => hq.1) (hs ▸ hr.tendsto : Tendsto r (𝓝 p) (𝓝 0))

#print axioms varying_shear
#print axioms shear_coordinates
end Closing.Saddle.GraphGrowth
