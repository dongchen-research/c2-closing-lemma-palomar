module

public import ClosingVerification.CenterInverse
public import ClosingVerification.FiveGraphs

@[expose] public section
/-! Families regular to second order in the space variables at
one parameter. These operations keep the same parameter for both graphs. -/
noncomputable section
namespace Closing.Saddle
open Filter Topology Center
set_option maxHeartbeats 1100000
variable {P E F G : Type} [TopologicalSpace P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] {p : P}

def RegularAt (p : P) (f : P → E → F) : Prop := ∀ x, Joint f (p,x)

namespace RegularAt

theorem const {f : E → F} (h : ContDiff ℝ 2 f) : RegularAt p (fun _ => f) :=
  fun _ => Joint.const h.contDiffAt

theorem comp {f : P → E → F} {g : P → F → G} (hg : RegularAt p g) (hf : RegularAt p f) :
    RegularAt p (fun q x => g q (f q x)) :=
  fun x => (hf x).comp (hg _)

theorem post {f : P → E → F} {g : F → G} (hf : RegularAt p f) (hg : ContDiff ℝ 2 g) :
    RegularAt p (fun q x => g (f q x)) := (const hg).comp hf

theorem pre {f : P → F → G} {g : E → F} (hf : RegularAt p f) (hg : ContDiff ℝ 2 g) :
    RegularAt p (fun q x => f q (g x)) := hf.comp (const hg)

theorem add {f g : P → E → F} (hf : RegularAt p f) (hg : RegularAt p g) :
    RegularAt p (fun q x => f q x + g q x) := by
  intro x
  have h := hf x
  have i := hg x
  refine ⟨?_,h.value.add i.value,?_,?_⟩
  · filter_upwards [h.smooth,i.smooth] with z hz iz
    exact hz.add iz
  · apply (h.first.add i.first).congr
    filter_upwards [h.smooth,i.smooth] with z hz iz
    exact ((first_diff hz).hasFDerivAt.add (first_diff iz).hasFDerivAt).fderiv.symm
  · apply (h.second.add i.second).congr
    filter_upwards [h.smooth,i.smooth] with z hz iz
    have he : fderiv ℝ (fun y => f z.1 y + g z.1 y) =ᶠ[𝓝 z.2]
        fun y => fderiv ℝ (f z.1) y + fderiv ℝ (g z.1) y := by
      filter_upwards [hz.eventually (by decide),iz.eventually (by decide)] with y hy iy
      exact ((first_diff hy).hasFDerivAt.add (first_diff iy).hasFDerivAt).fderiv
    exact (((second_diff hz).hasFDerivAt.add (second_diff iz).hasFDerivAt).fderiv.symm).trans
      he.fderiv_eq.symm

theorem sub {f g : P → E → F} (hf : RegularAt p f) (hg : RegularAt p g) :
    RegularAt p (fun q x => f q x - g q x) := by
  simp only [sub_eq_add_neg]
  exact hf.add (hg.post contDiff_id.neg)

theorem pair {f : P → E → F} {g : P → E → G} (hf : RegularAt p f) (hg : RegularAt p g) :
    RegularAt p (fun q x => (f q x,g q x)) := by
  let i : F → F × G := fun x => (x,0)
  let j : G → F × G := fun x => (0,x)
  have hi : ContDiff ℝ 2 i := contDiff_id.prodMk contDiff_const
  have hj : ContDiff ℝ 2 j := contDiff_const.prodMk contDiff_id
  have he : (fun q x => i (f q x) + j (g q x)) = fun q x => (f q x,g q x) := by
    funext q x; simp [i,j]
  rw [← he]
  exact (hf.post hi).add (hg.post hj)

theorem inverse [CompleteSpace E] {k : P → E ≃ E}
    (hf : RegularAt p (fun q => ⇑(k q))) (h₀ : k p = Equiv.refl _)
    (hl : ∀ q x y, dist ((k q).symm x) ((k q).symm y) ≤ 2*dist x y) :
    RegularAt p (fun q => ⇑(k q).symm) := by
  intro x
  have hj := hf ((k p).symm x)
  refine Center.inverse_joint (f := fun q => ⇑(k q)) (g := fun q => ⇑(k q).symm)
    hj ?_ ?_ (Eventually.of_forall fun z => ⟨(k z.1).apply_symm_apply z.2,
      Eventually.of_forall fun y => (k z.1).symm_apply_apply y⟩)
  · rw [h₀]
    exact ⟨ContinuousLinearEquiv.refl ℝ E, ((hasFDerivAt_id (𝕜 := ℝ) x).fderiv).symm⟩
  · have ht : ContinuousAt (fun z : P × E => (z.1,x)) (p,x) :=
      continuousAt_fst.prodMk_nhds continuousAt_const
    have hc : ContinuousAt (fun z : P × E => k z.1 x) (p,x) :=
      by
        have hjx : Tendsto (fun z : P × E => k z.1 z.2) (𝓝 (p,x)) (𝓝 (k p x)) := (hf x).value
        exact hjx.comp ht.tendsto
    have hd : Tendsto (fun z : P × E => 2 * dist z.2 (k z.1 x)) (𝓝 (p,x)) (𝓝 0) := by
      have t := (continuousAt_const (y := (2:ℝ))).mul (continuousAt_snd.dist hc)
      simpa only [Pi.mul_apply,h₀,Equiv.refl_apply,dist_self,mul_zero] using! t.tendsto
    rw [ContinuousAt,h₀]
    apply tendsto_iff_dist_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) _ hd
    filter_upwards with z
    simpa only [Equiv.symm_apply_apply] using! hl z.1 z.2 (k z.1 x)

end RegularAt
#print axioms RegularAt.pair
#print axioms RegularAt.inverse
end Closing.Saddle

