module

public import ClosingVerification.ExponentChartsMark

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Closing.Fold.Exponent
open Local Local.Escape Global Angular
set_option maxHeartbeats 800000
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [des : Closing.Design] [fig : Closing.OvalData]
variable {r : Rates} {ρ t : ℝ}

theorem reverse_iterate {g : Global.Diff} {n : ℕ} {x y : M} (h : g^[n] x = y) :
    (reverseDiff g)^[n] y = x := by
  have hi : Function.LeftInverse (reverseDiff g) g := g.homeo.symm_apply_apply
  rw [← h]
  exact hi.iterate n x

theorem coord_inverse (hρ : ρ ≠ 0) (ht : t ≠ 0)
    {g : Global.Diff} {n : ℕ} {x y : Ends}
    (hx : g^[n] (encode r ρ t x) = encode r ρ t y) :
    ∀ v, fderiv ℝ (coord r ρ t (reverseDiff g) n) y (fderiv ℝ (coord r ρ t g n) x v) = v := by
  have hn : g^[n] (encode r ρ t x) ∈ north := by rw [hx]; exact encode_north _ _ _ _
  have hm : (reverseDiff g)^[n] (encode r ρ t y) ∈ north := by
    rw [reverse_iterate (g := g) hx]; exact encode_north _ _ _ _
  have he : coord r ρ t g n x = y := by
    simp only [coord,Function.comp_apply,hx,decode_encode hρ ht]
  have hv : (coord r ρ t (reverseDiff g) n ∘ coord r ρ t g n) =ᶠ[𝓝 x] id := by
    have ha : Continuous (g^[n] ∘ encode r ρ t) :=
      (g.homeo.continuous.iterate n).comp (encode_cont r ρ t)
    filter_upwards [ha.continuousAt (open_north.mem_nhds hn)] with w hw
    change g^[n] (encode r ρ t w) ∈ north at hw
    simp only [coord,Function.comp_apply,encode_decode hρ ht hw]
    rw [reverse_iterate (g := g) (n := n) (x := encode r ρ t w) rfl,decode_encode hρ ht]
    rfl
  have hd : DifferentiableAt ℝ (coord r ρ t (reverseDiff g) n) (coord r ρ t g n x) := by
    rw [he]
    exact (coord_smooth (g := reverseDiff g) hm).differentiableAt (by decide)
  have hf := hv.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp x hd ((coord_smooth (g := g) hn).differentiableAt (by decide)),he,fderiv_id] at hf
  exact fun v => congrArg (fun A : Ends →L[ℝ] Ends => A v) hf

#print axioms coord_inverse
end Closing.Fold.Exponent

