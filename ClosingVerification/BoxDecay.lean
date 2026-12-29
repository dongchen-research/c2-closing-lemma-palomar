module

public import ClosingVerification.BoxFirst

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [des : Closing.Design] [fig : Closing.OvalData]
/-! The strong tails, with a common exponential bound on values and
derivatives in all the data at the two ends of the passage. -/
noncomputable section
namespace Closing.Local.Split.BoxForm
open Filter Topology Angular Saddle Saddle.GraphGrowth Passage Finset Saddle.Centered
open scoped NNReal
set_option maxHeartbeats 900000
variable {X W : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {G : Space X Y ℝ W → Space X Y ℝ W} {O : X ≃ₗᵢ[ℝ] X}
    {β A Λ σ C R : ℝ} {ε : ℝ≥0}
    {B : BoxForm G O β A Λ σ C ε}
    {n : ℕ} {F : Space X Y ℝ W → Saddle.Path n (X × Y) (ℝ × W)}

def low : Space X Y ℝ W →L[ℝ] Y :=
  (ContinuousLinearMap.snd ℝ X Y).comp (ContinuousLinearMap.fst ℝ _ _)
def high : Space X Y ℝ W →L[ℝ] W :=
  (ContinuousLinearMap.snd ℝ ℝ W).comp (ContinuousLinearMap.snd ℝ _ _)

def curve (F : Space X Y ℝ W → Saddle.Path n (X × Y) (ℝ × W)) (i : ℕ) :=
  fun z => F z (cut n i)

theorem smooth_curve (hf : ContDiff ℝ 2 F) (i : ℕ) :
    ContDiff ℝ 2 (curve F i) := contDiff_pi.mp hf (cut n i)

theorem eq_curve (h : B.Solves F) (i : ℕ) (hi : i < n) (z : Space X Y ℝ W) :
    curve F (i+1) z =
      (((-β) • O (curve F i z).1.1,B.H (curve F i z).1.2),
        (-A)*(curve F i z).2.1,B.M (curve F i z).2.2) + B.u (curve F i z) := by
  have h0 : cut n i = (⟨i,hi⟩ : Fin n).castSucc := Fin.ext (by simp [cut,hi.le])
  have h1 : cut n (i+1) = (⟨i,hi⟩ : Fin n).succ := Fin.ext (by simp [cut,hi])
  simp only [curve,h0,h1]
  exact ((h z _).mp rfl).2.2 ⟨i,hi⟩

theorem low_step (h : B.Solves F) (hf : ContDiff ℝ 2 F) (i : ℕ) (hi : i < n)
    (z : Space X Y ℝ W) (hx : ‖jetAt (curve F i) z‖ ≤ R) (he : 2*ε*R ≤ Λ) :
    ‖jetAt (low ∘ curve F (i+1)) z‖ ≤ (2*Λ)*‖jetAt (low ∘ curve F i) z‖ := by
  have hd := df (smooth_curve hf i) z
  have hl := (low (X := X) (W := W)).differentiableAt.comp z hd
  let u := fun x => (B.u x).1.2
  have hu : Centered u ε := B.hc.strong_component
  have hu' := (df hu.smooth _).comp z hd
  have heq : low ∘ curve F (i+1) = B.H ∘ (low ∘ curve F i) + u ∘ curve F i := by
    funext v
    rw [Function.comp_apply,eq_curve h i hi]
    rfl
  have hj := jetAt_plane (low (X := X) (W := W)) hu (B.hc.strong_value B.hp) (B.hc.strong_derivative B.hp) hd
  rw [heq,two_mul Λ,add_mul]
  refine (jetAt_add (B.H.differentiableAt.comp z hl) hu').trans (add_le_add
    ((jetAt_linear B.H hl).trans (mul_le_mul_of_nonneg_right B.dh.le (norm_nonneg _))) ?_)
  exact hj.trans
    (mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left hx (by positivity : (0:ℝ) ≤ 2*ε)).trans he)
      (norm_nonneg _))

theorem high_step (h : B.Solves F) (hf : ContDiff ℝ 2 F) (i : ℕ) (hi : i < n)
    (z : Space X Y ℝ W) (hx : ‖jetAt (curve F i) z‖ ≤ R) (he : σ*(2*ε*R) ≤ 1/2) :
    ‖jetAt (high ∘ curve F i) z‖ ≤ (2*σ)*‖jetAt (high ∘ curve F (i+1)) z‖ := by
  have hd := df (smooth_curve hf i) z
  have hl := (high (X := X) (W := W)).differentiableAt.comp z (df (smooth_curve hf (i+1)) z)
  let u := fun x => (B.u x).2.2
  have hu : Centered u ε := B.hc.fast_component
  have hu' := (df hu.smooth _).comp z hd
  have heq : high ∘ curve F i =
      B.M.symm.toContinuousLinearMap ∘ (high ∘ curve F (i+1) - u ∘ curve F i) := by
    funext v
    change (curve F i v).2.2 = B.M.symm ((curve F (i+1) v).2.2 - (B.u (curve F i v)).2.2)
    rw [eq_curve h i hi,Prod.snd_add,Prod.snd_add,add_sub_cancel_right,B.M.symm_apply_apply]
  have hs := (norm_nonneg _).trans B.dm.le
  have hj := jetAt_plane (high (X := X) (W := W)) hu (B.hc.fast_value B.hp) (B.hc.fast_derivative B.hp) hd
  have hj' := hj.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hx (by positivity : (0:ℝ) ≤ 2*ε)) (norm_nonneg _))
  have hh := (jetAt_linear B.M.symm.toContinuousLinearMap (hl.sub hu')).trans
    (mul_le_mul B.dm.le ((jetAt_sub hl hu').trans (add_le_add le_rfl hj')) (norm_nonneg _) hs)
  rw [← heq,mul_add,← mul_assoc σ (2*↑ε*R)] at hh
  linarith only [hh,mul_le_mul_of_nonneg_right he (norm_nonneg (jetAt (high ∘ curve F i) z))]

theorem tails (h : B.Solves F) (hf : ContDiff ℝ 2 F) (z : Space X Y ℝ W)
    (hx : ∀ i ≤ n, ‖jetAt (curve F i) z‖ ≤ R) (he : 2*ε*R ≤ Λ) (ht : σ*(2*ε*R) ≤ 1/2) :
    (∀ i ≤ n, ‖jetAt (low ∘ curve F i) z‖ ≤ (2*Λ)^i*R) ∧
    (∀ i ≤ n, ‖jetAt (high ∘ curve F i) z‖ ≤ (2*σ)^(n-i)*R) := by
  have hl := (norm_nonneg _).trans B.dh.le
  have hs := (norm_nonneg _).trans B.dm.le
  constructor
  · intro i hi
    induction i with
    | zero =>
      rw [pow_zero,one_mul]
      exact (jetAt_bound (low (X := X) (W := W)) (fun x => (norm_snd_le x.1).trans (norm_fst_le x))
        (df (smooth_curve hf 0) z)).trans (hx 0 hi)
    | succ i ih =>
      rw [pow_succ',mul_assoc (2*_ : ℝ)]
      exact (low_step h hf i hi z (hx i (by omega)) he).trans
        (mul_le_mul_of_nonneg_left (ih (by omega)) (by positivity))
  · intro i hi
    induction hi using Nat.decreasingInduction with
    | self =>
      rw [Nat.sub_self,pow_zero,one_mul]
      exact (jetAt_bound (high (X := X) (W := W)) (fun x => (norm_snd_le x.2).trans (norm_snd_le x))
        (df (smooth_curve hf n) z)).trans (hx n le_rfl)
    | of_succ i hi ih =>
      rw [show n-i = n-(i+1)+1 by omega,pow_succ',mul_assoc (2*_ : ℝ)]
      exact (high_step h hf i hi z (hx i hi.le) ht).trans
        (mul_le_mul_of_nonneg_left ih (by positivity))

#print axioms tails
end Closing.Local.Split.BoxForm
