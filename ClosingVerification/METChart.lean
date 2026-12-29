module

public import ClosingVerification.ExponentAmbient

@[expose] public section
/-! The differential of a chart transported along a two-sided orbit. The
derivative of the radial retraction is the identity on these vectors. -/
noncomputable section
open Function
open scoped Topology ContDiff
namespace Closing.Fold.Exponent
open Global Local Local.Escape Angular
set_option maxHeartbeats 1600000
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
set_option backward.isDefEq.respectTransparency false

def chartPath (g : Global.Diff) (e : Ends → M) : ℤ → Ends → M
  | .ofNat n => g^[n] ∘ e
  | .negSucc n => (reverseDiff g)^[n+1] ∘ e

private theorem chartPath_neg_nat (g : Global.Diff) (e : Ends → M) (n : ℕ) :
    chartPath g e (-(n : ℤ)) = (reverseDiff g)^[n] ∘ e := by
  cases n <;> rfl

private theorem chartPath_step (g : Global.Diff) (e : Ends → M) (n : ℤ) (x : Ends) :
    chartPath g e (n+1) x = g (chartPath g e n x) := by
  cases n with
  | ofNat n =>
    change g^[n+1] (e x) = g (g^[n] (e x))
    exact iterate_succ_apply' _ _ _
  | negSucc n =>
    rw [show Int.negSucc n + 1 = -(n : ℤ) by omega, chartPath_neg_nat]
    change (reverseDiff g)^[n] (e x) = g ((reverseDiff g)^[n+1] (e x))
    rw [iterate_succ_apply']
    exact (g.homeo.apply_symm_apply _).symm

def chartOrbit (g : Global.Diff) (e : Ends → M) (z : Ends) (n : ℤ) : Ends →L[ℝ] A :=
  fderiv ℝ (embed ∘ chartPath g e n) z

@[simp] theorem chartOrbit_nat (g : Global.Diff) (e : Ends → M) (z : Ends) (n : ℕ) :
    chartOrbit g e z (n : ℤ) = fderiv ℝ (embed ∘ g^[n] ∘ e) z := rfl

@[simp] theorem chartOrbit_neg_nat (g : Global.Diff) (e : Ends → M) (z : Ends) (n : ℕ) :
    chartOrbit g e z (-(n : ℤ)) = fderiv ℝ (embed ∘ (reverseDiff g)^[n] ∘ e) z := by
  rw [chartOrbit,chartPath_neg_nat]

private theorem iter_diff (g : Global.Diff) {e : Ends → M} (z : Ends)
    (he : DifferentiableAt ℝ (embed ∘ e) z) (n : ℕ) :
    DifferentiableAt ℝ (embed ∘ g^[n] ∘ e) z := by
  induction n with
  | zero => exact he
  | succ n ih =>
    have h : embed ∘ g^[n+1] ∘ e = radial g ∘ embed ∘ g^[n] ∘ e := by
      funext v
      simp only [comp_apply,iterate_succ_apply',radial_embed]
    rw [h]
    have hd : DifferentiableAt ℝ (radial g) ((embed ∘ g^[n] ∘ e) z) :=
      (g.forward _).differentiableAt (by decide)
    exact hd.comp (f := embed ∘ g^[n] ∘ e) z ih

private theorem orbit_chain (g : Global.Diff) {e : Ends → M} (z : Ends)
    (he : DifferentiableAt ℝ (embed ∘ e) z) (p : ℤ → M)
    (hp : ∀ n, p (n+1) = g (p n)) (hz : e z = p 0) :
    (∀ n v, fderiv ℝ (radial id) (embed (p n)) (chartOrbit g e z n v) =
        chartOrbit g e z n v) ∧
    (∀ n v, fderiv ℝ (radial g) (embed (p n)) (chartOrbit g e z n v) =
        chartOrbit g e z (n+1) v) := by
  have heq (n : ℤ) : chartPath g e n z = p n := by
    induction n using Int.induction_on with
    | zero => exact hz
    | succ i ih => rw [chartPath_step,hp,ih]
    | pred i ih =>
      apply g.homeo.injective
      rw [←chartPath_step,←hp,sub_add_cancel,ih]
  have hd (n : ℤ) : DifferentiableAt ℝ (embed ∘ chartPath g e n) z := by
    cases n with
    | ofNat n => exact iter_diff g z he n
    | negSucc n => exact iter_diff (reverseDiff g) z he (n+1)
  constructor
  · intro n v
    have hid : radial id ∘ embed ∘ chartPath g e n = embed ∘ chartPath g e n := by
      funext w
      simp only [comp_apply,radial_embed,id_eq]
    have ht : DifferentiableAt ℝ (radial id) ((embed ∘ chartPath g e n) z) :=
      (retract_smooth _).differentiableAt (by decide)
    have h := fderiv_comp z ht (hd n)
    rw [hid,comp_apply,heq] at h
    exact congrArg (fun L : Ends →L[ℝ] A => L v) h.symm
  · intro n v
    have hid : radial g ∘ embed ∘ chartPath g e n = embed ∘ chartPath g e (n+1) := by
      funext w
      simp only [comp_apply,radial_embed,chartPath_step]
    have ht : DifferentiableAt ℝ (radial g) ((embed ∘ chartPath g e n) z) :=
      (g.forward _).differentiableAt (by decide)
    have h := fderiv_comp z ht (hd n)
    rw [hid,comp_apply,heq] at h
    exact congrArg (fun L : Ends →L[ℝ] A => L v) h.symm

variable [des : Closing.Design] [fig : Closing.OvalData]

theorem chart_orbit (g : Global.Diff) {r : Rates} {ρ t : ℝ} (hρ : 0 < ρ) (ht : 0 < t)
    (j : ℕ) (z : Ends) (p : ℤ → M) (hp : ∀ n, p (n+1) = g (p n)) :
    let e := (reverseDiff g)^[j] ∘ encode r ρ t
    e z = p 0 → Function.Injective (chartOrbit g e z 0) ∧
      (∀ n v, fderiv ℝ (radial id) (embed (p n)) (chartOrbit g e z n v) =
        chartOrbit g e z n v) ∧
      (∀ n v, fderiv ℝ (radial g) (embed (p n)) (chartOrbit g e z n v) =
        chartOrbit g e z (n+1) v) := by
  intro e hz
  have he : DifferentiableAt ℝ (embed ∘ e) z :=
    (iterate_smooth r ρ t (reverseDiff g) j).differentiable (by decide) _
  refine ⟨?_,orbit_chain g z he p hp hz⟩
  intro x y h
  by_contra hn
  have hs : 0 < ‖chartOrbit g e z 0 (x-y)‖ :=
    ambient_pos (g := reverseDiff g) (r := r) (z := z) hρ.ne' ht.ne' (sub_ne_zero.mpr hn) j
  rw [map_sub,h,sub_self,norm_zero] at hs
  exact lt_irrefl _ hs

#print axioms chart_orbit
end Closing.Fold.Exponent
