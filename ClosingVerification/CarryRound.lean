module

public import ClosingVerification.CarryDigits

@[expose] public section
/-! Exact composition of four affine links interspersed with three
low passages. The same algebra covers observed and comparison rounds. -/
namespace Closing.CarryImprovement
variable [des : Design]
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
open DigitsReal
noncomputable section

def weights (g : V) : Three :=
  ![(1+g 1)*(1+g 2)*(1+g 3), (1+g 2)*(1+g 3), 1+g 3]

def slope (g : V) := (1+g 0)*(1+g 1)*(1+g 2)*(1+g 3) - 1

def round (d g err : V) (b h : Three) (w : ℝ) : ℝ :=
  let w₁ := (1+g 0)*w + d 0 + err 0 + b 0 + h 0
  let w₂ := (1+g 1)*w₁ + d 1 + err 1 + b 1 + h 1
  let w₃ := (1+g 2)*w₂ + d 2 + err 2 + b 2 + h 2
  (1+g 3)*w₃ + d 3 + err 3

theorem aux (d g err : V) (b h : Three) (w : ℝ) :
    round d g err b h w - w = intercept d b (weights g) + slope g * w +
      (∑ i, weights g i * h i) +
      (err 3 + ∑ i, weights g i * err i.castSucc) := by
  norm_num [round,intercept,weights,slope,Fin.sum_univ_three]
  ring

private theorem small_sum {α : Three} {u : ℝ} (h : ∀ i, |α i| ≤ u) :
    |∑ i, α i| ≤ 3*u := by
  rw [Fin.sum_univ_three,abs_le]
  constructor <;> linarith [abs_le.mp (h 0),abs_le.mp (h 1),abs_le.mp (h 2)]

theorem round_error {d g err : V} {b h Y : Three} {w c u : ℝ}
    (hp : ∀ i, |weights g i| ≤ 2) (he : ∀ i, |err i| ≤ u)
    (hm : ∀ i, |weights g i * h i - Y i| ≤ u)
    (hs : |slope g * (w-c)| ≤ u) :
    |round d g err b h w - w -
      (intercept d b (weights g) + slope g*c + ∑ i, Y i)| ≤ 11*u := by
  have hq (i : Fin 3) : |weights g i * err i.castSucc| ≤ 2*u := by
    rw [abs_mul]
    exact mul_le_mul (hp i) (he i.castSucc) (abs_nonneg _) (by norm_num)
  have ha := small_sum hm
  rw [Finset.sum_sub_distrib] at ha
  rw [aux,abs_le]
  constructor <;> linarith [abs_le.mp ha,abs_le.mp (small_sum hq),abs_le.mp hs,abs_le.mp (he 3)]

theorem opposite {d g err : V} {b h Y : Three} {w u : ℝ} {e : Fin 4}
    (hp : ∀ i, |weights g i| ≤ 2) (he : ∀ i, |err i| ≤ u)
    (hm : ∀ i, |weights g i * h i - Y i| ≤ u)
    (hs : |slope g * (w-digit e)| ≤ u)
    (hw : |round d g err b h w - w| ≤ u) :
    |intercept d b (weights g) + slope g*digit e + ∑ i, Y i| ≤ 12*u := by
  have h' := round_error (d := d) (b := b) hp he hm hs
  rw [abs_le]
  constructor <;> linarith [abs_le.mp h',abs_le.mp hw]

/-- Apply the same composition at the central input. The hypotheses
are single-link, single-passage and endpoint comparison errors prior
to division by r = θ^4. J i is the signed first variation at the contact. -/
theorem mainexp {θ C M : ℝ} {d g err : V} {b h G T J : Three}
    {w D : ℝ} {e : Fin 4}
    (ht : 0 < θ) (hm : 0 ≤ M) (hc : 1 ≤ C) (ht' : θ ≤ 1)
    (hp : ∀ i, |weights g i| ≤ 2)
    (hp' : ∀ i, |weights g i - 1| ≤ C * θ^3)
    (he : ∀ i, |err i| ≤ C * θ^4 * θ^2)
    (h0 : ∀ i, |h i| ≤ C * θ^4)
    (h1 : ∀ i, |h i - θ^4 * (G i * (T i)^4 * kappa e + θ * J i)| ≤
      C * θ^4 * (θ^2 + θ * M^5))
    (hs : |slope g * (w-(1-θ^4)*digit e)| ≤ C * θ^4 * θ^2)
    (hw : |θ^4 * D - (round d g err b h w - w)| ≤ C * θ^4 * θ^2) :
    |D - (intercept d b (weights g) / θ^4 + ((1-θ^4)*slope g / θ^4) * digit e +
      kappa e * (∑ i, G i * (T i)^4) + θ * (∑ i, J i))| ≤
      24*C^2 * (θ^2 + θ * M^5) := by
  let R := θ^2 + θ * M^5
  let Y := fun i => θ^4 * (G i * (T i)^4 * kappa e + θ * J i)
  have hc' : 0 < C := by linarith
  have hC : C ≤ C^2 := by nlinarith
  have hR : θ^2 ≤ R := le_add_of_nonneg_right (by positivity)
  have hR' : θ^3 ≤ R := le_trans
    (pow_le_pow_of_le_one ht.le ht' (by decide : 2 ≤ (3:ℕ))) hR
  have hC' : C*θ^4*R ≤ C^2*θ^4*R :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC (by positivity))
      (le_trans (by positivity) hR)
  have hC'' : C*θ^4*θ^2 ≤ 2*C^2*θ^4*R := by
    have a := mul_le_mul_of_nonneg_left hR (show 0 ≤ C*θ^4 by positivity)
    linarith [show 0 ≤ C*θ^4*θ^2 by positivity]
  have hY (i : Fin 3) : |weights g i * h i - Y i| ≤ 2*C^2*θ^4*R := by
    have hu := mul_le_mul (hp' i) (h0 i) (abs_nonneg _) (by positivity)
    rw [← abs_mul] at hu
    have hv : |h i - Y i| ≤ C*θ^4*R := h1 i
    have hz := mul_le_mul_of_nonneg_left hR' (show 0 ≤ C^2*θ^4 by positivity)
    rw [abs_le]
    constructor <;> linarith [abs_le.mp hu,abs_le.mp hv]
  have ha := round_error (d := d) (b := b) hp (fun i => (he i).trans hC'') hY (hs.trans hC'')
  have hsum : ∑ i, Y i = θ^4 * (kappa e * (∑ i, G i * (T i)^4) + θ * (∑ i, J i)) := by
    simp only [Y,Fin.sum_univ_three]
    ring
  rw [hsum] at ha
  change |_ - _| ≤ 24*C^2 * R
  rw [abs_le]
  constructor <;> field_simp <;> linarith [abs_le.mp ha,abs_le.mp hw]

#print axioms aux
#print axioms opposite
#print axioms mainexp
end
end Closing.CarryImprovement

