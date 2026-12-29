module

public import ClosingVerification.CarryImprovement

@[expose] public section
/-! Project the observed equations before estimating individual displacements. -/
namespace Closing.CarryImprovement
variable [des : Design]
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
open DigitsReal
noncomputable section

variable {C θ : ℝ} {d : V} {b shift : Three}

/-- The functional e₂ − (1−c₂)e₀ − c₂e₃ kills affine vectors.
It is strictly positive on the normalized fourth-order coefficient. -/
theorem project {a l S t : ℝ} (hs : 0 ≤ S) (ht : 0 ≤ t)
    (h : ∀ e, |a + l * digit e + S * kappa e| ≤ S / 40 + 7*t) :
    S ≤ 32*t ∧ |a| ≤ 73*t := by
  have h₀ := abs_le.mp (h 0)
  have h₂ := abs_le.mp (h 2)
  have h₃ := abs_le.mp (h 3)
  simp only [digit_zero,digit_three,mul_zero,mul_one,add_zero] at h₀ h₃
  have hk : 1 ≤ kappa 2 - (1-digit 2)*kappa 0 - digit 2*kappa 3 := by
    have hm := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (digit_le 2))
      (show kappa 0 ≤ 0 by linarith [kappa_zero])
    have hm' := mul_le_mul_of_nonneg_left kappa_three.2.le (digit_nonneg 2)
    linarith [digit_le 2,kappa_two]
  have h0 : |kappa 0| ≤ 2 := abs_le.mpr (by constructor <;> linarith [kappa_zero])
  have hS : S ≤ 32*t := by
    have hm := mul_le_mul_of_nonneg_left h₀.1 (sub_nonneg.mpr (digit_le 2))
    have hm' := mul_le_mul_of_nonneg_left h₃.1 (digit_nonneg 2)
    linarith [mul_le_mul_of_nonneg_left hk hs]
  have hS' := mul_le_mul_of_nonneg_left (abs_le.mp h0).1 hs
  have hS'' := mul_le_mul_of_nonneg_left (abs_le.mp h0).2 hs
  refine ⟨hS, abs_le.mpr ?_⟩
  constructor <;> linarith

theorem weighted {P G : Three} {Y : Fin 3 → V} {a : ℝ}
    (h : Rounds C θ d b shift)
    (hg : ∀ i, 1 ≤ C * G i)
    (ho : ∀ e, |intercept d b P + a * digit e + ∑ i, Y i e| ≤ C * θ^4)
    (hy : ∀ i e, |Y i e - (G i * (offset d b shift i)^4) * kappa e| ≤
      C * (θ^4 + |offset d b shift i|^5 + θ^2 * |offset d b shift i|^3)) :
    (∀ i, |offset d b shift i| ≤ 8*C*θ) ∧ |intercept d b P| ≤ 73*(C*θ^4) := by
  let L := offset d b shift
  let u := fun i => G i * (L i)^4
  have hc : 0 < C := lt_of_lt_of_le zero_lt_one h.one
  have ht := h.pos
  have hg' (i) : 0 ≤ G i := by
    by_contra! hn
    linarith [hg i, mul_neg_of_pos_of_neg hc hn]
  have hu (i) : 0 ≤ u i := mul_nonneg (hg' i) (by positivity)
  have hp (e) :
      |intercept d b P + a * digit e + (∑ i, u i) * kappa e| ≤
      (∑ i, u i)/40 + 7*(C*θ^4) := by
    have he (i) : |Y i e - u i * kappa e| ≤ u i / 40 + 2*C * θ^4 :=
      (hy i e).trans (absorb h.one h.pos h.tiny (h.local_bound i) (hg i))
    have ha := abs_le.mp (ho e)
    rw [Fin.sum_univ_three] at ha ⊢
    refine abs_le.mpr ?_
    constructor <;> linarith [abs_le.mp (he 0),abs_le.mp (he 1),abs_le.mp (he 2)]
  obtain ⟨hS,hA⟩ := project (Finset.sum_nonneg fun i _ => hu i) (by positivity) hp
  refine ⟨fun i => ?_,hA⟩
  have hi : u i ≤ 32 * (C * θ^4) := le_trans
    (Finset.single_le_sum (f := u) (fun j _ => hu j) (Finset.mem_univ i)) hS
  have hm : (L i)^4 ≤ 32*C^2*θ^4 := by
    unfold u at hi
    linarith [mul_le_mul_of_nonneg_left hi hc.le,
      mul_le_mul_of_nonneg_right (hg i) (show 0 ≤ (L i)^4 by positivity)]
  have hm' : |L i|^4 ≤ (8*C*θ)^4 := by
    rw [Even.pow_abs (by decide : Even 4)]
    have hC2 : 1 ≤ C^2 := by nlinarith [h.one]
    linarith [mul_le_mul_of_nonneg_right hC2 (show 0 ≤ C^2*θ^4 by positivity),
      show 0 ≤ C^2*θ^4 by positivity]
  exact le_of_pow_le_pow_left₀ (by decide : (4:ℕ) ≠ 0) (by positivity) hm'

private theorem early (h : Rounds C θ d b shift) (hl : ∀ i, |offset d b shift i| ≤ 8*C*θ) :
    ∀ i : Fin 3, |d i.castSucc| ≤ 19*C*θ := by
  have h0 := abs_le.mp (hl 0)
  have h1 := abs_le.mp (hl 1)
  have h2 := abs_le.mp (hl 2)
  norm_num [offset] at h0 h1 h2
  have hs0 := abs_le.mp (h.hs 0)
  have hs1 := abs_le.mp (h.hs 1)
  have hs2 := abs_le.mp (h.hs 2)
  have hb0 := abs_le.mp (h.hb 0)
  have hb1 := abs_le.mp (h.hb 1)
  intro i
  fin_cases i <;> norm_num <;> rw [abs_le] <;> constructor <;> linarith

theorem improve_core (h : Rounds C θ d b shift) :
    (∀ i, |offset d b shift i| ≤ 8*C*θ) ∧
    (∀ j, |d j| ≤ 64*C*θ) ∧ |total d b| ≤ 140*C^2*θ^4 := by
  obtain ⟨P,G,Y,a,hP,hg,ho,hy⟩ := h.observations
  obtain ⟨hl,ha⟩ := weighted h hg ho hy
  have he := early h hl
  have hc : 0 < C := lt_of_lt_of_le zero_lt_one h.one
  have ht := h.pos
  have hi (i : Fin 3) : |(P i - 1)*(d i.castSucc + b i)| ≤ 20*C^2*θ^4 := by
    have hm : |d i.castSucc + b i| ≤ 20*C*θ := by
      linarith [abs_add_le (d i.castSucc) (b i),h.hb i,he i]
    rw [abs_mul]
    exact (mul_le_mul (hP i) hm (abs_nonneg _) (by positivity)).trans (by apply le_of_eq; ring)
  have hb : |total d b| ≤ 140*C^2*θ^4 := by
    have ha' := abs_le.mp ha
    have h0 := abs_le.mp (hi 0)
    have h1 := abs_le.mp (hi 1)
    have h2 := abs_le.mp (hi 2)
    norm_num [intercept,Fin.sum_univ_three] at ha' h0 h1 h2
    have hC : C ≤ C^2 := by nlinarith [h.one]
    rw [total,Fin.sum_univ_four,Fin.sum_univ_three,abs_le]
    constructor <;> linarith [mul_le_mul_of_nonneg_right hC (show 0 ≤ θ^4 by positivity),
      show 0 ≤ C^2*θ^4 by positivity]
  have hθ := scale_small h.one ht.le h.tiny
  have ht3 : θ^3 ≤ θ := by
    simpa using (pow_le_pow_of_le_one ht.le hθ (by decide : 1 ≤ (3:ℕ)))
  have hm : |total d b| ≤ 2*C*θ := by
    have hC : C ≤ C^2 := by nlinarith [h.one]
    have hCt : 100*C*θ ≤ 1 := by linarith [h.tiny,mul_le_mul_of_nonneg_right hC ht.le]
    have hCt3 : 100*C*θ^3 ≤ 1 := by
      linarith [mul_le_mul_of_nonneg_left ht3 (show 0 ≤ 100*C by positivity)]
    linarith [mul_le_mul_of_nonneg_right hCt3 (show 0 ≤ C*θ by positivity),
      show 0 ≤ C*θ by positivity]
  have H0 := abs_le.mp (he 0)
  have H1 := abs_le.mp (he 1)
  have H2 := abs_le.mp (he 2)
  have H3 := abs_le.mp hm
  norm_num [total,Fin.sum_univ_four,Fin.sum_univ_three] at H0 H1 H2 H3
  have b0 := abs_le.mp (h.hb 0)
  have b1 := abs_le.mp (h.hb 1)
  have b2 := abs_le.mp (h.hb 2)
  refine ⟨hl,?_,hb⟩
  intro j
  fin_cases j <;> norm_num <;> rw [abs_le] <;> constructor <;> linarith

theorem improve (h : Rounds C θ d b shift) :
    (∀ i, |offset d b shift i / θ| ≤ 8*C^2) ∧
    (∀ j, |d j| ≤ 100*C^4*θ) ∧ |total d b| ≤ 1000*C^5*θ^4 := by
  obtain ⟨hl,hd,hb⟩ := improve_core h
  have ht := h.pos
  have hc : 0 < C := lt_of_lt_of_le zero_lt_one h.one
  refine ⟨fun i => ?_,fun j => ?_,?_⟩
  · rw [abs_div,abs_of_pos ht, div_le_iff₀ ht]
    have hc' : C ≤ C^2 := by nlinarith [h.one]
    linarith [hl i,mul_le_mul_of_nonneg_right hc' ht.le]
  · have hc' : C ≤ C^4 := by simpa using
      (pow_le_pow_right₀ h.one (by decide : 1 ≤ (4:ℕ)))
    linarith [hd j,mul_le_mul_of_nonneg_right hc' ht.le, show 0 ≤ C*θ by positivity]
  · have hc' : C^2 ≤ C^5 := pow_le_pow_right₀ h.one (by decide)
    linarith [mul_le_mul_of_nonneg_right hc' (show 0 ≤ θ^4 by positivity),
      show 0 ≤ C^2*θ^4 by positivity]

theorem displacement (h : Rounds C θ d b shift) (i : Fin 4) :
    |width i * d i| ≤ 128*C*θ := by
  have hw : |width i| ≤ 2 := width_abs i
  rw [abs_mul]
  linarith [(mul_le_mul_of_nonneg_right hw (abs_nonneg (d i))),
    (improve_core h).2.1 i]

#print axioms weighted
#print axioms improve
#print axioms displacement
end
end Closing.CarryImprovement

