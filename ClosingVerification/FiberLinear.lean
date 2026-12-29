module

public import ClosingVerification.FiberCone

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [des : Closing.Design] [fig : Closing.OvalData]
/-! The two saddle steps and the mark separate both cone boundaries,
independently of the scalar translation in the mark. -/
noncomputable section
open Real Set
namespace Closing.Local.Escape
open Angular Global

structure Fast (s : Rates) : Prop where
  a : 2 ≤ s.a
  lam : s.lam ≤ 1/2

variable {R : ℝ} {s : Rates}

theorem flip_norm (v : Y) : ‖flip v‖ = ‖v‖ := by
  have h (w : Y) : ‖flip w‖ ≤ ‖w‖ := by
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    intro i
    cases i using Fin.cases with
    | zero => simpa [flip] using norm_le_pi_norm w 0
    | succ i => simpa [flip] using (show ‖tail w i‖ ≤ ‖w‖ from norm_le_pi_norm w i.succ)
  exact le_antisymm (h _) (by simpa using h (flip v))

theorem two_big {q j : Bool} {x y : Block} (hr : 0 < R) (hx : x ≠ 0) (hy : y ≠ 0)
    (h₀ : y.1 = x.1) (h₁ : 2 * up q x ≤ up j y)
    (h₂ : 2 * down j y ≤ down q x) : Carries R q j x y := by
  have he : edge R y = edge R x := by rw [edge,h₀,edge]
  refine ⟨fun h => ?_,fun h => ?_,by rw [h₀]; exact id⟩
  · have hp := h.pos hr hx
    exact ⟨by linarith [h.1],by linarith [h.2]⟩
  · have hp := h.pos hr hy
    exact ⟨by linarith [h.1],by linarith [h.2]⟩

theorem two_paths {q j : Bool} {p a : Path} (hr : 0 < R)
    (h : ∀ t x, a.f t (p.f t x) = x)
    (he : ∀ w, (p.f 1 w).1 = w.1 ∧ 2 * up q w ≤ up j (p.f 1 w) ∧
      2 * down j (p.f 1 w) ≤ down q w) : Preserves R q j (p.lift 1) := by
  refine paths h fun w hw => two_big hr hw ?_ (he w).1 (he w).2.1 (he w).2.2
  intro hz
  have h₁ := h 1 w
  rw [hz] at h₁
  have h₂ : a.f 1 0 = 0 := by simpa using a.scale 1 0 0
  exact hw (h₁.symm.trans h₂)

namespace Fast
variable (hf : Fast s)
include hf

theorem high (v : Y) : 2*‖v‖ ≤ ‖s.lam⁻¹ • v‖ := by
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr s.hl)]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  rw [← one_div,le_div_iff₀ s.hl]
  linarith [hf.lam]

theorem low (v : Y) : 2*‖s.lam • v‖ ≤ ‖v‖ := by
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos s.hl,← mul_assoc]
  exact mul_le_of_le_one_left (norm_nonneg _) (by linarith [hf.lam])

theorem p (hr : 0 < R) (C : Collar) (z : Base) :
    Preserves R false false ((s.pPatch C).φ z 1) := by
  apply two_paths hr (Path.left π (log s.a) (log s.lam) 0)
  intro w
  simp only [Path.positive,Path.thenPath,Path.spin_pi]
  simp [Path.diag,Path.shift,exp_neg,exp_log s.ha,exp_log s.hl,up,down,Prod.norm_def,
    norm_mul,Real.norm_eq_abs,abs_of_pos s.ha,-le_max_iff]
  rw [mul_max_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 2)]
  refine ⟨max_le_max (mul_le_mul_of_nonneg_right hf.a (abs_nonneg _)) (hf.high _),?_⟩
  exact (hf.low _).trans_eq (flip_norm _)

theorem q (hr : 0 < R) (C : Collar) (z : Base) :
    Preserves R true true ((s.qPatch C).φ z 1) := by
  apply two_paths hr (Path.left π (log (s.a⁻¹)) (log s.lam) 0)
  intro w
  simp only [Path.positive,Path.thenPath,Path.spin_pi]
  simp [Path.diag,Path.shift,exp_neg,exp_log s.ha,exp_log s.hl,up,down,Prod.norm_def,
    norm_mul,Real.norm_eq_abs,abs_of_pos s.ha,-le_max_iff]
  rw [mul_max_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 2)]
  refine ⟨hf.high _,max_le_max ?_ ((hf.low _).trans_eq (flip_norm _))⟩
  rw [← mul_assoc]
  apply mul_le_of_le_one_left (abs_nonneg _)
  rw [← div_eq_mul_inv]
  exact (div_le_one s.ha).mpr hf.a

theorem mark (hr : 0 < R) (r ξ ζ : ℝ) (C : Collar) (z : Base) :
    Preserves R true false ((s.markPatch r ξ ζ C).φ z 1) := by
  apply two_paths hr (Path.left 0 (log (1+ζ)) (log s.lam) (r*(1-ξ)))
  intro w
  simp only [Path.positive,Path.thenPath,Path.spin_zero]
  simp only [Path.diag,Path.shift,one_mul,exp_neg,exp_log s.hl,up,down,
    Bool.false_eq_true,ite_false,ite_true,Prod.norm_def]
  exact ⟨trivial,(hf.high _).trans (le_max_right _ _),(hf.low _).trans (le_max_right _ _)⟩

#print axioms mark
#print axioms p
#print axioms q
end Fast
end Closing.Local.Escape

