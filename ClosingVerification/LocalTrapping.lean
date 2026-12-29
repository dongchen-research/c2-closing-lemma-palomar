module

public import ClosingVerification.LocalEscape

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [des : Closing.Design] [fig : Closing.OvalData]

/-! Both strict escape inequalities for the switch in the two chart
norms. Here U = (t,W), the last input block is l, and the output
blocks are the shear difference and the signed coordinate permutation
of U. -/
noncomputable section
open Set Filter Topology Metric
namespace Closing.Local
open Global Angular

private theorem cons_norm {n : ℕ} (t : ℝ) (W : Fin n → ℝ) :
    ‖cons t W‖ = max ‖t‖ ‖W‖ := by
  apply le_antisymm
  · apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro i
    cases i using Fin.cases with
    | zero => exact le_max_left _ _
    | succ i =>
      rw [cons_succ]
      exact (norm_le_pi_norm W i).trans (le_max_right _ _)
  · apply max_le
    · exact norm_le_pi_norm (cons t W) 0
    · apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
      intro i
      simpa only [cons_succ] using norm_le_pi_norm (cons t W) i.succ

theorem switch_norm (t : ℝ) (W : Y) :
    ‖(-(W 0),cons t (tail W))‖ = ‖(t,W)‖ := by
  have he : ‖W‖ = max ‖W 0‖ ‖tail W‖ := by
    simpa only [cons_tail] using cons_norm (W 0) (tail W)
  rw [Prod.norm_def,norm_neg,cons_norm,Prod.norm_def,he,max_left_comm]

def Expansion (G : (ℝ × Y) → Y → Y) (R : ℝ) : Prop :=
  ∀ u l, R ≤ ‖u‖ → ‖l‖ ≤ 2*‖u‖ → 4*‖u‖ ≤ ‖G u l‖

theorem Expansion.traps {R : ℝ} {G : (ℝ × Y) → Y → Y}
    (h : Expansion G R) (hr : 0 < R) (t : ℝ) (W l : Y) :
    let L := (-(W 0),cons t (tail W))
    let U := G (t,W) l - l
    (‖l‖ ≤ ‖(t,W)‖ → R ≤ ‖(t,W)‖ →
      3*‖L‖ ≤ ‖U‖ ∧ ‖L‖ < ‖U‖ ∧ R < ‖U‖) ∧
    (‖U‖ ≤ ‖L‖ → R ≤ ‖L‖ →
      2*‖(t,W)‖ < ‖l‖ ∧ ‖(t,W)‖ < ‖l‖ ∧ R < ‖l‖) := by
  dsimp only
  rw [switch_norm]
  have hh := norm_le_norm_sub_add (G (t,W) l) l
  constructor
  · intro hl ht
    have hg := h (t,W) l ht (by linarith)
    exact ⟨by linarith,by linarith,by linarith⟩
  · intro hl ht
    have hlt : 2*‖(t,W)‖ < ‖l‖ := by
      by_contra! ho
      have hg := h (t,W) l ht ho
      linarith
    exact ⟨hlt,by linarith,by linarith⟩

#print axioms switch_norm
#print axioms Expansion.traps
end Closing.Local
