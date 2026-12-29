module

public import ClosingVerification.PerturbImplicitAugment
public import ClosingVerification.PerturbImplicitTrack
public import ClosingVerification.PerturbRowsCells

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [des : Closing.Design] [fig : Closing.OvalData]

/-! Affine endpoint in physical interval coordinates, together with
direct criteria for the comparison and actual residuals. -/
noncomputable section
open Filter Set Topology Metric
namespace Closing.PerturbImplicit
open Angular Fold Fold.Nominal Fold.Nominal.RoundBox LinkRound DigitsReal
set_option maxHeartbeats 1450000
set_option synthInstance.maxHeartbeats 100000
variable {Δ : ℝ} {d : Switch.Data Δ} {i : Fin 3} {j : Fin 4}
    {s C M N U V w v ε δ : ℝ} {z : Direction} {φ : Switch.Params}
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

abbrev Point (F : Type) := Joint Arguments F

def input : Arguments →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ (Left × Right)
def row := load input

def outputZero : Angular.V →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
  { toFun := Local.Y₀
    map_add' := fun x y => by simp [Local.Y₀]; ring
    map_smul' := fun r x => by simp [Local.Y₀]; ring }
def outputOne : Angular.V →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
  { toFun := Local.Y₁
    map_add' := fun x y => by simp [Local.Y₁,Quadrics.M₂]; ring
    map_smul' := fun r x => by simp [Local.Y₁,Quadrics.M₂]; ring }

def obs (s : ℝ) (a b : Angular.V →L[ℝ] ℝ) := (1-s^4) • (a + s^4 • b)

theorem obs_le (a b : Angular.V →L[ℝ] ℝ) (hs : s^4 ≤ 1) :
    ‖obs s a b‖ ≤ ‖a‖ + ‖b‖ := by
  unfold obs
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by linarith : 0 ≤ 1-s^4)]
  refine (mul_le_of_le_one_left (norm_nonneg _) (by linarith [show 0 ≤ s^4 by positivity])).trans ?_
  apply (norm_add_le _ _).trans
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ s^4)]
  exact add_le_add le_rfl (mul_le_of_le_one_left (norm_nonneg _) hs)

def readD (s : ℝ) : Point F →L[ℝ] Ends :=
  ((obs s outputZero outputOne).comp jointPoint).prod 0

def read (s V : ℝ) (x : Point F) : Ends :=
  ((1-s^4)*(Local.Y₀ x.2.1 + s^4 * Local.Y₁ x.2.1) + s^5*V,0,0)

theorem read_eq (s V : ℝ) (x : Point F) :
    read s V x = readD (F := F) s x + ((s^5*V,0,0) : Ends) := by
  exact Prod.ext rfl (zero_add _).symm

theorem readD_le (hs : s^4 ≤ 1) :
    ‖(readD (F := F) s : Point F →L[ℝ] Ends)‖ ≤ ‖outputZero‖ + ‖outputOne‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  change ‖(obs s outputZero outputOne x.2.1,(0:Left × Right))‖ ≤ _
  rw [Prod.norm_def,norm_zero,max_eq_left (norm_nonneg _)]
  exact ((obs s outputZero outputOne).le_opNorm _).trans
    (mul_le_mul (obs_le _ _ hs)
      ((le_max_left _ _).trans (le_max_right _ _)) (norm_nonneg _) (by positivity))

theorem read_diff (s V : ℝ) (x : Point F) :
    fderiv ℝ (read s V) x = readD (F := F) s := by
  have he : (read s V : Point F → Ends) = fun y => readD (F := F) s y + (s^5*V,0,0) :=
    funext (read_eq s V)
  rw [he]
  exact ((readD (F := F) s).hasFDerivAt (x := x) |>.add_const ((s^5*V,0,0) : Ends)).fderiv

structure Error {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (f g : X → Y) (x : X) (ε : ℝ) : Prop where
  smooth : ContDiffAt ℝ 2 f x
  value : ‖f x - g x‖ ≤ ε
  first : ‖fderiv ℝ f x - fderiv ℝ g x‖ ≤ ε
  hess : ‖second f x - second g x‖ ≤ ε

theorem read_second (s V : ℝ) (x : Point F) :
    second (read s V) x = 0 := by
  have he : (fderiv ℝ (read s V) : Point F → Point F →L[ℝ] Ends) = fun _ => readD (F := F) s :=
    funext (read_diff s V)
  rw [second,he]
  simp

theorem terminal_read {D : Point F → Ends} {x : Point F}
    (h : Error D (read s V) x ε) (hs : s^4 ≤ 1) (hm : ‖outputZero‖+‖outputOne‖ ≤ M) (y : Point F) :
    Terminal D (read s V) x y M ε := by
  have hb : ‖(readD (F := F) s : Point F →L[ℝ] Ends)‖ ≤ M := (readD_le hs).trans hm
  refine ⟨h.smooth,?_,?_,?_,?_,?_,read_second _ _ _⟩
  · have he : (read s V : Point F → Ends) = fun u => readD (F := F) s u + (s^5*V,0,0) :=
      funext (read_eq s V)
    rw [he]; fun_prop
  · apply (norm_sub_le_norm_sub_add_norm_sub _ (read s V x) _).trans
    apply add_le_add h.value
    rw [read_eq,read_eq,add_sub_add_right_eq_sub,← map_sub]
    exact ((readD (F := F) s).le_opNorm (x-y)).trans (mul_le_mul_of_nonneg_right hb (norm_nonneg _))
  · have hj := h.first
    rw [read_diff] at hj
    rw [read_diff]
    exact hj
  · rw [read_diff]
    exact hb
  · simpa only [read_second,sub_zero] using h.hess

#print axioms terminal_read
end Closing.PerturbImplicit
