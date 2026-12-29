module

public import ClosingVerification.METDerivative

@[expose] public section
/-! The growth rates on the tangent space, directly in terms of the
Fréchet derivatives of the positive and negative iterates. -/
noncomputable section
open Function
namespace Closing.Fold.Exponent
open Global Local Local.Escape Angular MET
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false

/-- The radial extension agrees with the given iterate on the product of
spheres. Only tangent vectors enter these limits. -/
def LyapunovSpectrum (g : Global.Diff) (x : M) (χ : Fin 28 → ℝ) : Prop :=
  ∃ b : Module.Basis (Fin 28) ℝ (tangent x), ∀ v : tangent x, v ≠ 0 →
    Rate χ (b.repr v) (fun n => ‖fderiv ℝ (radial (g^[n])) (embed x) (v : A)‖) ∧
    Rate (fun i => -χ i) (b.repr v)
      (fun n => ‖fderiv ℝ (radial (g.homeo.symm^[n])) (embed x) (v : A)‖)

private theorem radial_succ (g : Global.Diff) (n : ℕ) :
    radial (g^[n+1]) = radial g ∘ radial (g^[n]) := by
  funext z
  change embed (g^[n+1] (Local.retract z)) = radial g (embed (g^[n] (Local.retract z)))
  rw [radial_embed,iterate_succ_apply']

private theorem radial_iter_diff (g : Global.Diff) (x : M) (n : ℕ) :
    DifferentiableAt ℝ (radial (g^[n])) (embed x) := by
  induction n with
  | zero => exact radial_diff x
  | succ n ih =>
    rw [radial_succ]
    have hd : DifferentiableAt ℝ (radial g) (radial (g^[n]) (embed x)) := by
      rw [radial_embed]
      exact (g.forward _).differentiableAt (by decide)
    exact hd.comp (f := radial (g^[n])) _ ih

private theorem derivative_iterate (g : Global.Diff) (x : M) (v : A) (n : ℕ) :
    fderiv ℝ (radial (g^[n+1])) (embed x) v =
      MET.deriv g (g^[n] x) (fderiv ℝ (radial (g^[n])) (embed x) v) := by
  have hd : DifferentiableAt ℝ (radial g) (radial (g^[n]) (embed x)) := by
    rw [radial_embed]
    exact (g.forward _).differentiableAt (by decide)
  rw [radial_succ, fderiv_comp _ hd (radial_iter_diff g x n), radial_embed,
    ContinuousLinearMap.comp_apply]
  rfl

theorem TangentRegular.intrinsic {g : Global.Diff} {x : M} {χ : Fin 28 → ℝ}
    (h : TangentRegular g x χ) : LyapunovSpectrum g x χ := by
  obtain ⟨p,B,b,h0,hp,hb,hT,hS,hr⟩ := h
  subst x
  refine ⟨b,fun v hv => ?_⟩
  let c := b.repr v
  let V (n : ℤ) := ∑ j, c j • B n j
  have hinit : V 0 = (v : A) := by
    have e := congrArg (tangent (p 0)).subtype (b.sum_repr v)
    simpa only [V,c,hb,map_sum,map_smul,Submodule.subtype_apply] using e
  have hmem (n : ℤ) : V n ∈ tangent (p n) :=
    Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hT n j)
  have step (n : ℤ) : MET.deriv g (p n) (V n) = V (n+1) := by
    simp only [V,map_sum,map_smul,hS]
  have ip (n : ℕ) : p (n:ℤ) = g^[n] (p 0) := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Nat.cast_succ,hp,ih,iterate_succ_apply']
  have im (n : ℕ) : p (-(n:ℤ)) = (reverseDiff g)^[n] (p 0) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      apply g.homeo.injective
      rw [← hp,show -(↑(n+1) : ℤ)+1 = -(n:ℤ) by omega,ih,iterate_succ_apply']
      exact (g.homeo.apply_symm_apply _).symm
  have hf (n : ℕ) : V (n:ℤ) = fderiv ℝ (radial (g^[n])) (embed (p 0)) (v : A) := by
    induction n with
    | zero => exact hinit.trans ((mem_tangent _ _).mp v.property).symm
    | succ n ih =>
      rw [Nat.cast_succ, ←step, ip, ih, derivative_iterate]
  have hi (n : ℕ) : V (-(n:ℤ)) =
      fderiv ℝ (radial ((reverseDiff g)^[n])) (embed (p 0)) (v : A) := by
    induction n with
    | zero => exact hinit.trans ((mem_tangent _ _).mp v.property).symm
    | succ n ih =>
      rw [derivative_iterate,← im,← ih]
      have e := deriv_inverse g _ _ (hmem (-(↑(n+1) : ℤ)))
      change fderiv ℝ (radial g.homeo.symm) (embed (g.homeo _)) _ = _ at e
      rw [← hp,step,show -(↑(n+1) : ℤ)+1 = -(n:ℤ) by omega] at e
      exact e.symm
  have hc : ∃ i, c i ≠ 0 := by
    by_contra! he
    apply hv
    simpa only [show ∀ i, b.repr v i = 0 from he,zero_smul,Finset.sum_const_zero]
      using (b.sum_repr v).symm
  have h := hr c hc
  change Rate χ c (fun n : ℕ => ‖V (n:ℤ)‖) ∧
    Rate (fun i => -χ i) c (fun n : ℕ => ‖V (-(n:ℤ))‖) at h
  simp only [hf,hi] at h
  exact h

#print axioms TangentRegular.intrinsic
end Closing.Fold.Exponent
