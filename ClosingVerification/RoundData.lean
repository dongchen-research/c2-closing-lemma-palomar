module

public import ClosingVerification.NoCycle
public import ClosingVerification.CarryObserved

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [des : Closing.Design]

/-! From the errors of one four-link composition to the expansion used
at every depth. Here s = r^(1/4), so the central comparison is made
before dividing by s^4 and the remainder in a record is divided by s. -/
noncomputable section
namespace Closing.Window
open DigitsReal Rotation Phase Filter Topology Set
local instance : Fact (0 < (1:ℝ)) := ⟨one_pos⟩
variable {M J : Type} [NormedAddCommGroup M] [NormedSpace ℝ M]
    [NormedAddCommGroup J] [NormedSpace ℝ J]
variable {F : Variation M J} {b θ C : ℝ} {L : ℕ} {x y : Record M J} {f : Tape M J}

open Carry CarryImprovement
variable {s A R B Δ ε : ℝ}

def budget (A : ℝ) : ℝ :=
  2 + A + 24*A^2 + (140*(roundConstant A)^2)^4

theorem budget_bounds (hA : 1 ≤ A) :
    2 ≤ budget A ∧ A ≤ budget A ∧ 24*A^2 ≤ budget A ∧
    (140*(roundConstant A)^2)^4 ≤ budget A := by
  unfold budget
  have h := sq_nonneg A
  have h' : 0 ≤ (140*(roundConstant A)^2)^4 := by positivity
  refine ⟨?_,?_,?_,?_⟩ <;> linarith

theorem control_T {u : V} {G : Three} (hA : 1 ≤ A) (hs : 0 < s) (h1 : s ≤ 1)
    (hg : ∀ i, 1 ≤ A * G i)
    (h3 : |u 3| ≤ 140*(roundConstant A)^2 * s^3) :
    let q := ∑ i : Fin 3, G i * u i.castSucc ^ 4
    0 ≤ q ∧ ‖u‖^4 ≤ budget A * (q+s) := by
  intro q
  have hapos : 0 < A := by linarith
  have hG (i) : 0 ≤ G i := nonneg_of_mul_nonneg_right (by linarith [hg i]) hapos
  have hq : 0 ≤ q := Finset.sum_nonneg fun i _ => mul_nonneg (hG _) (by positivity)
  obtain ⟨hc,ha,_,hd⟩ := budget_bounds hA
  have hc' : 0 ≤ budget A := by linarith
  have hu (i : Fin 3) : |u i.castSucc|^4 ≤ budget A * (q+s) := by
    have hi : G i * u i.castSucc ^ 4 ≤ q :=
      Finset.single_le_sum (f := fun j : Fin 3 => G j * u j.castSucc ^ 4)
        (fun j _ => mul_nonneg (hG _) (by positivity)) (Finset.mem_univ i)
    calc
      _ = 1 * u i.castSucc ^ 4 := by rw [Even.pow_abs (by decide : Even 4),one_mul]
      _ ≤ A * G i * u i.castSucc ^ 4 :=
        mul_le_mul_of_nonneg_right (hg i) (by positivity)
      _ = A * (G i * u i.castSucc ^ 4) := mul_assoc _ _ _
      _ ≤ budget A * (q+s) := mul_le_mul ha (by linarith)
        (mul_nonneg (hG _) (by positivity)) hc'
  have hlast : |u 3|^4 ≤ budget A * (q+s) := by
    have hh := pow_le_pow_left₀ (abs_nonneg _) h3 4
    rw [mul_pow,← pow_mul] at hh
    exact hh.trans (mul_le_mul hd (le_trans
      (show s^(3*4) ≤ s by simpa using (pow_le_pow_of_le_one hs.le h1 (by decide : 1 ≤ (3*4:ℕ)))) (by linarith)) (by positivity) hc')
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ (fun j => |u j|) Finset.univ_nonempty
  have hn : ‖u‖ ≤ |u i| :=
    (pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr fun j => by
      rw [Real.norm_eq_abs]; exact hi j (Finset.mem_univ _)
  refine ⟨hq,(pow_le_pow_left₀ (norm_nonneg u) hn 4).trans ?_⟩
  fin_cases i
  · exact hu 0
  · exact hu 1
  · exact hu 2
  · exact hlast

abbrev LinkScalars := Fin 4 → ℝ → ℝ
def centerD (w : LinkScalars) : V := fun e => w e 0
def SmallLinks (ε : ℝ) (w : LinkScalars) :=
  ∀ e t, |t| ≤ 21/10 → |w e t| ≤ ε

/-- The comparison at the four central inputs. D is the next weighted
displacement. Link errors and low-passage increments are still separate. -/
structure Central (F : Variation M J) (A s : ℝ) (x : Record M J) (d D : V) where
  g : V
  G : Three
  first : Fin 4 → Three
  start : V
  linkError : Fin 4 → V
  low : Fin 4 → Three
  hp : ∀ i, |weights g i| ≤ 2
  hp' : ∀ i, |weights g i - 1| ≤ A*s^3
  hg : ∀ i, 1 ≤ A*G i
  height : H x = ∑ i : Fin 3, G i * (T x i.castSucc)^4
  response : ∀ e, (∑ i, first e i) = F.output (z x) (jet x) e
  bound : ∀ e, |F.output (z x) (jet x) e| ≤ A
  link : ∀ e i, |linkError e i| ≤ A*s^4*s^2
  low_size : ∀ e i, |low e i| ≤ A*s^4
  low_taylor : ∀ e i, |low e i - s^4 *
    (G i * (T x i.castSucc)^4 * kappa e + s * first e i)| ≤
      A*s^4*(s^2 + s*‖T x‖^5)
  slope_err : ∀ e, |slope g * (start e - (1-s^4)*digit e)| ≤ A*s^4*s^2
  terminal : ∀ e, |s^4 * D e -
    (round d g (linkError e) (inc s x) (low e) (start e) - start e)| ≤ A*s^4*s^2
  residual : ∀ e, s * err x e = D e -
    (intercept d (inc s x) (weights g) / s^4 +
    ((1-s^4)*slope g / s^4)*digit e + kappa e * H x + s * F.output (z x) (jet x) e)

variable {d D : V}
theorem central_error (c : Central F A s x d D) (hA : 1 ≤ A)
    (hs : 0 < s) (hs' : s ≤ 1) :
    ‖err x‖ ≤ budget A * (‖T x‖^5 + s) := by
  have hc := (budget_bounds hA).1
  have hp : 0 ≤ budget A := by linarith
  refine (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ budget A * (‖T x‖^5 + s))).mpr ?_
  intro e
  have h := mainexp (T := fun i : Fin 3 => T x i.castSucc) (G := c.G) (J := c.first e)
    hs (norm_nonneg (T x)) hA hs' c.hp c.hp' (c.link e) (c.low_size e) (c.low_taylor e)
    (c.slope_err e) (c.terminal e)
  rw [← c.height, c.response, ← c.residual,abs_mul,abs_of_pos hs] at h
  rw [Real.norm_eq_abs]
  apply le_of_mul_le_mul_left _ hs
  refine h.trans <| (mul_le_mul_of_nonneg_right
    (budget_bounds hA).2.2.1 (by positivity)).trans_eq ?_
  ring

theorem central_expansion {d' : V} (c : Central F A s x d (weightedD d'))
    (hA : 1 ≤ A) (hs : 0 < s) (hs' : s ≤ 1) (hx : Coordinates s x d)
    (hr : Rounds (roundConstant A) s d (inc s x) (shift s x)) :
    Expansion F (budget A) s x d' := by
  have h3 : |T x 3| ≤ 140*(roundConstant A)^2 * s^3 := by
    rw [show T x = _ from hx]
    change |total d (inc s x) / s| ≤ _
    rw [abs_div,abs_of_pos hs,div_le_iff₀ hs]
    exact (improve_core hr).2.2.trans_eq (by ring)
  have h := control_T hA hs hs' c.hg h3
  dsimp only at h
  rw [← c.height] at h
  refine ⟨h.1,h.2,central_error c hA hs hs',intercept d (inc s x) (weights c.g) / s^4,
    (1-s^4)*slope c.g / s^4,?_⟩
  funext e
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,aff]
  rw [c.residual e]
  ring

theorem link_improve {w : LinkScalars} (c : Central F A s x d (weightedD (centerD w)))
    (hΔ : 0 < Δ) (he : 100*Δ < ε) (hsep : Separated Δ)
    (hs : 0 < s) (hsmall : s*(A+B) ≤ 2*Δ) (hb : ‖err x‖ ≤ B)
    (hends : ∀ e, ∃ (y z : ℝ) (i j : Fin 4), |y - digit i| ≤ 2*Δ ∧
      |z - digit j| ≤ 2*Δ ∧ |y - z - w e 0| ≤ Δ)
    (hosc : ∀ e t, |t| ≤ 21/10 → |w e t - w e 0| ≤ Δ) :
    SmallLinks ε w := by
  refine digit_test (a := intercept d (inc s x) (weights c.g) / s^4)
    (l := (1-s^4)*slope c.g / s^4) (H := H x) hsep hΔ he ?_ hends hosc
  intro e
  have hE : |err x e| ≤ B := (pi_norm_le_iff_of_nonneg
    ((norm_nonneg _).trans hb)).mp hb e
  have hh := mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans
    (add_le_add (c.bound e) hE)) hs.le
  have h := c.residual e
  unfold weightedD centerD at h
  rw [← abs_of_pos hs, ← abs_mul] at hh
  have hr : s * (F.output (z x) (jet x) e + err x e) =
      width e * w e 0 - (intercept d (inc s x) (weights c.g) / s^4 +
        ((1-s^4)*slope c.g / s^4)*digit e + H x * kappa e) := by linarith
  rw [← hr]
  rw [abs_of_pos hs] at hh
  exact hh.trans hsmall

#print axioms central_expansion
#print axioms link_improve
end Closing.Window
