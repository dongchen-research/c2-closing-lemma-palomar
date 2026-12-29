module

public import DigitSeparation
public import ClosingVerification.ClosingCore
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Tactic.FunProp

@[expose] public section
/-! The generic four real parameters in the dynamical argument. -/
noncomputable section
namespace Closing
open Module Filter Topology
open Analytic.Digits

namespace Design
def nominal : V := ![-13/32, -9/32, 3/32, 101/102]

structure Nearby (x : V) : Prop where
  d1 : 124/1000 < digit x 1 ∧ digit x 1 < 126/1000
  d2 : 499/1000 < digit x 2 ∧ digit x 2 < 501/1000
  lam : 1 < (x 3)⁻¹ ∧ (x 3)⁻¹ < 253/250
  k0 : -2 < kappa x 0 ∧ kappa x 0 < -1
  k1 : -4 < kappa x 1 ∧ kappa x 1 < -2
  k2 : 8 < kappa x 2 ∧ kappa x 2 < 12
  k3 : 0 < kappa x 3 ∧ kappa x 3 < 2
  scale : 0 < scale x

theorem weight_exists (x : V) (hx : AlgebraicIndependent ℚ x) :
    ∃ w : V, ∀ v : V, (∑ i, w i*v i) = 0 ↔ v ∈ N₀ x := by
  let e := LinearEquiv.ofFinrankEq (R:=ℝ) (V ⧸ N₀ x) ℝ
    (by rw [(lemma_2_1 hx).1,finrank_self])
  let f := e.toLinearMap.comp (N₀ x).mkQ
  refine ⟨fun i => f (Pi.single i 1),fun v => ?_⟩
  have he : (∑ i, f (Pi.single i 1)*v i) = f v := by
    have hv : (∑ i : Fin 4, v i • (Pi.single i 1 : V)) = v := by
      funext i
      simp [Finset.sum_apply,Pi.single_apply]
    simpa only [map_sum,map_smul,smul_eq_mul,mul_comm] using congrArg f hv
  rw [he]
  change e (Submodule.Quotient.mk v) = 0 ↔ _
  rw [map_eq_zero_iff e e.injective,Submodule.Quotient.mk_eq_zero]

end Design

class Design where
  C : V
  lam : ℝ
  w : V
  center_sum : C 3 = -C 0 - C 1 - C 2
  independent : AlgebraicIndependent ℚ ![C 0, C 1, C 2, lam]
  nearby : Design.Nearby ![C 0, C 1, C 2, lam]
  annihilates : ∀ v : V, (∑ i, w i*v i) = 0 ↔ v ∈ N₀ ![C 0, C 1, C 2, lam]

namespace Design

@[instance_reducible] def ofTuple (x : V) (hx : AlgebraicIndependent ℚ x) (hn : Nearby x) : Design := by
  have he : (![center x 0, center x 1, center x 2, x 3] : V) = x := by
    funext i
    fin_cases i <;> rfl
  refine ⟨center x,x 3,(weight_exists x hx).choose,rfl,?_,?_,?_⟩
  · rwa [he]
  · rwa [he]
  · rw [he]
    exact (weight_exists x hx).choose_spec

def params (d : Design) : V := ![d.C 0,d.C 1,d.C 2,d.lam]

theorem center_eq (d : Design) : center d.params = d.C := by
  funext i
  fin_cases i <;> first | rfl | exact d.center_sum.symm

theorem w_ne (d : Design) (i : Fin 4) : d.w i ≠ 0 := by
  intro h
  apply (lemma_2_1 d.independent).2.1 i
  apply (d.annihilates _).mp
  simp [Pi.single_apply,h]

#print axioms ofTuple
end Design
end Closing
end

namespace Closing.DigitsReal
open Module
noncomputable section
abbrev V := Fin 4 → ℝ
variable [des : Design]
set_option linter.concreteInstances false

def digit : V :=
  ![0,(des.C 1-des.C 0)/(des.C 3-des.C 0),(des.C 2-des.C 0)/(des.C 3-des.C 0),1]
def width : V := ![1,des.lam⁻¹,des.lam⁻¹,1]
def centered (i : Fin 4) : ℝ := des.C i
def kappa (i : Fin 4) : ℝ := (centered i * (1 + centered i ^ 2) ^ 2)⁻¹
def columns : Fin 3 → V := ![fun _ => 1, digit, kappa]
def N₀ := Submodule.span ℝ (Set.range columns)

theorem digit_param : digit = Analytic.Digits.digit des.params := by
  funext i
  fin_cases i
  · exact (Analytic.Digits.digit_zero _).symm
  · simp [digit,Analytic.Digits.digit,Analytic.Digits.mid,Analytic.Digits.scale,
      des.center_eq,sub_div]
    ring
  · simp [digit,Analytic.Digits.digit,Analytic.Digits.mid,Analytic.Digits.scale,
      des.center_eq,sub_div]
    ring
  · exact (Analytic.Digits.digit_three des.independent).symm

theorem digit_formula (i : Fin 4) : digit i = (des.C i-des.C 0)/(des.C 3-des.C 0) := by
  rw [digit_param]
  simp [Analytic.Digits.digit,Analytic.Digits.mid,Analytic.Digits.scale,des.center_eq,sub_div]
  ring

theorem kappa_param : kappa = Analytic.Digits.kappa des.params := by
  funext i
  simp only [kappa,centered,Analytic.Digits.kappa,des.center_eq]

theorem N₀_param : N₀ = Analytic.Digits.N₀ des.params := by
  unfold N₀ columns
  rw [digit_param,kappa_param]
  rfl

theorem independent : LinearIndependent ℝ columns := by
  have h := (Analytic.Digits.ofIndependent des.independent).independent
  have hk : (Analytic.Digits.ofIndependent des.independent).κ = Analytic.Digits.kappa des.params := by
    funext i
    let x := des.params
    change ((Analytic.Digits.scale x * (Analytic.Digits.digit x i - Analytic.Digits.mid x)) *
      (1 + (Analytic.Digits.scale x * (Analytic.Digits.digit x i - Analytic.Digits.mid x))^2)^2)⁻¹
      = Analytic.Digits.kappa x i
    rw [Analytic.Digits.centered (x := x) des.independent i]
    rfl
  unfold columns
  rw [digit_param,kappa_param]
  unfold Analytic.Digits.Data.columns at h
  rw [hk] at h
  exact h

theorem dimension : finrank ℝ N₀ = 3 := by
  unfold N₀
  rw [finrank_span_eq_card independent, Fintype.card_fin]

theorem lemma_2_1 :
    finrank ℝ (V ⧸ N₀) = 1 ∧
    (∀ i : Fin 4, Pi.single i (1 : ℝ) ∉ N₀) ∧
    (∀ (D : V) (i j : Fin 4 → Fin 4), (∀ e, D e = digit (i e) - digit (j e)) →
      (fun e => width e * D e) ∈ N₀ → D = 0) := by
  rw [N₀_param,digit_param]
  exact Analytic.Digits.lemma_2_1 des.independent

theorem codimension : finrank ℝ (V ⧸ N₀) = 1 := lemma_2_1.1

theorem no_coordinate (i : Fin 4) : Pi.single i (1 : ℝ) ∉ N₀ := lemma_2_1.2.1 i

theorem separation (i j : Fin 4 → Fin 4)
    (h : (fun e => width e * (digit (i e) - digit (j e))) ∈ N₀) :
    ∀ e, digit (i e) - digit (j e) = 0 := by
  have he := lemma_2_1.2.2 _ i j (fun _ => rfl) h
  exact fun e => congrFun he e

def row : V →ₗ[ℝ] ℝ where
  toFun x := des.w 0*x 0 + des.w 1*x 1 + des.w 2*x 2 + des.w 3*x 3
  map_add' x y := by simp only [Pi.add_apply]; ring
  map_smul' a x := by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

theorem row_zero_iff (v : V) : row v = 0 ↔ v ∈ N₀ := by
  rw [N₀_param]
  have hh := des.annihilates v
  rw [Fin.sum_univ_four] at hh
  exact hh
theorem row_zero {v : V} (h : v ∈ N₀) : row v = 0 := (row_zero_iff v).mpr h

@[simp] theorem digit_zero : digit 0 = 0 := rfl
@[simp] theorem digit_three : digit 3 = 1 := rfl
theorem digit_one : 124/1000 < digit 1 ∧ digit 1 < 126/1000 := by
  rw [digit_param]; exact des.nearby.d1
theorem digit_two : 499/1000 < digit 2 ∧ digit 2 < 501/1000 := by
  rw [digit_param]; exact des.nearby.d2
theorem kappa_zero : -2 < kappa 0 ∧ kappa 0 < -1 := by
  rw [kappa_param]; exact des.nearby.k0
theorem kappa_one : -4 < kappa 1 ∧ kappa 1 < -2 := by
  rw [kappa_param]; exact des.nearby.k1
theorem kappa_two : 8 < kappa 2 ∧ kappa 2 < 12 := by
  rw [kappa_param]; exact des.nearby.k2
theorem kappa_three : 0 < kappa 3 ∧ kappa 3 < 2 := by
  rw [kappa_param]; exact des.nearby.k3
theorem lam_inv : 1 < des.lam⁻¹ ∧ des.lam⁻¹ < 253/250 := des.nearby.lam
theorem lam_pos : 0 < des.lam := inv_pos.mp (by linarith [lam_inv])
theorem lam_le : des.lam ≤ 1 := le_of_lt ((one_lt_inv₀ lam_pos).mp lam_inv.1)

theorem digit_nonneg (i : Fin 4) : 0 ≤ digit i := by
  fin_cases i <;> norm_num <;> linarith [digit_one,digit_two]
theorem digit_le (i : Fin 4) : digit i ≤ 1 := by
  fin_cases i <;> norm_num <;> linarith [digit_one,digit_two]
theorem digit_abs (i : Fin 4) : |digit i| ≤ 1 := by
  rw [abs_of_nonneg (digit_nonneg i)]
  exact digit_le i
theorem digit_sep (i j : Fin 4) (h : i ≠ j) : 1/10 ≤ |digit i - digit j| := by
  rw [le_abs]
  fin_cases i <;> fin_cases j <;> norm_num at * <;>
    first | left; linarith [digit_one,digit_two] | right; linarith [digit_one,digit_two]

theorem width_ge (i : Fin 4) : 1 ≤ width i := by
  fin_cases i <;> norm_num [width] <;> linarith [lam_inv]
theorem width_le (i : Fin 4) : width i ≤ 253/250 := by
  fin_cases i <;> norm_num [width] <;> linarith [lam_inv]
theorem width_pos (i : Fin 4) : 0 < width i := zero_lt_one.trans_le (width_ge i)
theorem width_abs (i : Fin 4) : |width i| ≤ 2 := by
  rw [abs_of_pos (width_pos i)]
  linarith [width_le i]

#print axioms independent
#print axioms lemma_2_1
#print axioms row_zero
#print axioms digit_sep
end
end Closing.DigitsReal
