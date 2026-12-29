module

public import ClosingVerification.ManePoint
public import ClosingVerification.METTheorem
public import ClosingVerification.METTransport
public import ClosingVerification.METChart
public import ClosingVerification.ExponentRegular
public import ClosingVerification.ExponentShift

@[expose] public section
/-! The derivative on the sphere product, and transfer of regularity to
the charts used in the construction. The same list works in every chart. -/
noncomputable section
open MeasureTheory Function
open scoped Closing.Mane
namespace Closing.Fold.Exponent
open Global Local Local.Escape Angular MET
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false

def TangentRegular (g : Global.Diff) (x : M) (χ : Fin 28 → ℝ) : Prop :=
  MET.RegularOrbit g.homeo tangent (MET.deriv g) x χ

theorem derivative_oseledets (g : Global.Diff) (ν : ProbabilityMeasure M)
    (hν : Ergodic (g : M → M) (ν : Measure M)) :
    ∃ χ : Fin 28 → ℝ, ∀ᵐ x ∂(ν : Measure M), TangentRegular g x χ :=
  MET.oseledets g.homeo tangent (MET.deriv g) (deriv_cont g) closed_tangent
    dim_tangent (deriv_inj g) (deriv_map g) ν hν

private theorem coord_ne (b : Module.Basis (Fin 28) ℝ Ends) {v : Ends} (hv : v ≠ 0) :
    ∃ i, b.repr v i ≠ 0 := by
  by_contra! h
  apply hv
  simpa only [h,zero_smul,Finset.sum_const_zero] using (b.sum_repr v).symm

private theorem pull_back {g : Global.Diff} {p : ℤ → M} {B : ℤ → Fin 28 → A}
    (b : Module.Basis (Fin 28) ℝ (tangent (p 0)))
    (h0 : ∀ j, B 0 j = (b j : A))
    (ht : ∀ n j, B n j ∈ tangent (p n))
    (hs : ∀ n j, MET.deriv g (p n) (B n j) = B (n+1) j)
    (D : ℤ → Ends →L[ℝ] A) (hi : Injective (D 0))
    (hm : ∀ n v, D n v ∈ tangent (p n))
    (hd : ∀ n v, MET.deriv g (p n) (D n v) = D (n+1) v) :
    ∃ a : Module.Basis (Fin 28) ℝ Ends, ∀ v n, D n v = ∑ i, a.repr v i • B n i := by
  let J := (D 0).toLinearMap.codRestrict (tangent (p 0)) (hm 0)
  have hj : Injective J := fun _ _ h => hi (congrArg Subtype.val h)
  have dim : Module.finrank ℝ Ends = Module.finrank ℝ (tangent (p 0)) := by
    rw [dim_tangent]
    simp [Ends,LinkRound.Triple,Right,Left,Angular.Y,Angular.Clock,Module.finrank_prod]
  let F := LinearEquiv.ofBijective J
    ⟨hj,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim).mp hj⟩
  let a := b.map F.symm
  have hb (i : Fin 28) (n : ℤ) : D n (a i) = B n i := by
    induction n using Int.induction_on with
    | zero =>
      rw [h0]
      exact congrArg Subtype.val (F.apply_symm_apply (b i))
    | succ k ih =>
      rw [←hd,ih,hs]
    | pred k ih =>
      apply deriv_inj g _ (hm _ _) (ht _ _)
      rw [hd,hs,sub_add_cancel,ih]
  refine ⟨a, fun v n => ?_⟩
  have h := congrArg (D n) (a.sum_repr v).symm
  simpa only [map_sum,map_smul,hb] using h

set_option linter.concreteInstances false in
theorem TangentRegular.in_chart [Closing.Design] [Closing.OvalData] {g : Global.Diff} {x : M} {χ : Fin 28 → ℝ}
    (h : TangentRegular g x χ) {r : Rates} {ρ t : ℝ} (hρ : 0 < ρ) (ht : 0 < t)
    (j : ℕ) (z : Ends) :
    let e := (reverseDiff g)^[j] ∘ encode r ρ t
    e z = x → RegularSpectrum (lengths e g z) (lengths e (reverseDiff g) z) χ := by
  intro e he
  obtain ⟨p,B,b,h0,hp,hb,hT,hS,hr⟩ := h
  have he' := he.trans h0.symm
  clear he
  subst x
  obtain ⟨hi,hm,hd⟩ := chart_orbit g (r := r) hρ ht j z p hp he'
  obtain ⟨a,ha⟩ := pull_back (g := g) b hb hT hS (chartOrbit g e z) hi
    (fun n v => (mem_tangent _ _).mpr (hm n v)) hd
  refine ⟨a,?_,?_⟩
  · intro v hv
    have h := (hr (a.repr v) (coord_ne a hv)).1
    simp only [← ha,chartOrbit_nat] at h
    exact h
  · intro v hv
    have h := (hr (a.repr v) (coord_ne a hv)).2
    simp only [← ha,chartOrbit_neg_nat] at h
    exact h

#print axioms derivative_oseledets
#print axioms TangentRegular.in_chart
end Closing.Fold.Exponent
