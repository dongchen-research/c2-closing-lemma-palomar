module

public import System
public import Family
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra

@[expose] public section
/-!
Section 10.2. The finite and infinite contact tests for the chosen tuple.
All nonzero factors follow from algebraic independence. The field used
in the resultant argument contains every coefficient parameter except τ.
-/
noncomputable section
namespace C2.Transfer
open C2.Compatibility.Special Closing.Analytic.Polar
open scoped IntermediateField.algebraAdjoinAdjoin

def tanR (l : Label) : ℂ := 1 - (Lab l).2.1
def tanS (l : Label) : ℂ := 1 - (Lab l).2.2.1

theorem tan_ne (l : Label) : tanR l ^ 2 + tanS l ^ 2 ≠ 0 := by
  cases l <;> norm_num [tanR,tanS,Lab]

abbrev tauField (p : Tuple) := IntermediateField.adjoin ℚ (p '' {i | i ≠ Param.tau})

variable (p : Tuple)

theorem tauField_mem (i : Param) (h : i ≠ .tau) : p i ∈ tauField p :=
  IntermediateField.subset_adjoin ℚ _ ⟨i,h,rfl⟩

theorem digit_mem (e : Digit) : digit p e ∈ tauField p := by
  have ha := tauField_mem p .c₀ (by decide)
  have hb := tauField_mem p .c₁ (by decide)
  have hc := tauField_mem p .c₂ (by decide)
  cases e
  · exact ha
  · exact hb
  · exact hc
  · exact (tauField p).neg_mem ((tauField p).add_mem ((tauField p).add_mem ha hb) hc)

theorem piD_mem (l : Label) : piD p l ∈ tauField p := by
  have hh : (2:ℂ) ∈ tauField p := by
    simp
  cases l
  · exact (tauField p).neg_mem ((tauField p).inv_mem hh)
  · exact (tauField p).neg_mem ((tauField p).inv_mem ((tauField p).mul_mem hh
      ((tauField p).add_mem (tauField p).one_mem (tauField_mem p .g (by decide)))))
  · exact (tauField p).zero_mem

theorem Lab_mem (l : Label) : (Lab l).1 ∈ tauField p ∧ (Lab l).2.1 ∈ tauField p := by
  cases l <;> simp [Lab]

theorem poly_coeff_mem : a₀ p ∈ tauField p ∧ a₁ p ∈ tauField p ∧ a₂ p ∈ tauField p := by
  have ha := tauField_mem p .c₀ (by decide)
  have hb := tauField_mem p .c₁ (by decide)
  have hc := tauField_mem p .c₂ (by decide)
  have hd := digit_mem p .d
  have hm {x y : ℂ} := (tauField p).mul_mem (x := x) (y := y)
  have hs {x y : ℂ} := (tauField p).add_mem (x := x) (y := y)
  have hn {x : ℂ} := (tauField p).neg_mem (x := x)
  have he := hs (hs (hm ha hb) (hm ha hc)) (hm hb hc)
  exact ⟨hn (hm (hm (hm ha hb) hc) hd),
    hs (hm (hm ha hb) hc) (hm he hd),
    hn (hs he (hm (hs (hs ha hb) hc) hd))⟩

variable (hp : AlgebraicIndependent ℚ p)

include hp in
theorem tau_tr : Transcendental (tauField p) (p .tau) := by
  intro h
  let s := {i : Param | i ≠ Param.tau}
  exact hp.transcendental_adjoin (show Param.tau ∉ s from fun hh => hh rfl)
    (h.restrictScalars (Algebra.adjoin ℚ (p '' s)))

section Polynomial
open MvPolynomial

private def witness : Tuple
  | .c₀ => 1
  | .c₁ => 2
  | .c₂ => 3
  | .lam => 3
  | .g => 2
  | _ => 1

private abbrev R := MvPolynomial Param ℚ
private def dPoly : Digit → R
  | .a => X .c₀
  | .b => X .c₁
  | .c => X .c₂
  | .d => -(X .c₀ + X .c₁ + X .c₂)

private theorem evd (e : Digit) : aeval p (dPoly e) = digit p e := by
  cases e <;> simp [dPoly,digit]

private def a1Poly : R :=
  X .c₀*X .c₁*X .c₂ + (X .c₀*X .c₁+X .c₀*X .c₂+X .c₁*X .c₂)*dPoly .d
private def a2Poly : R :=
  -(X .c₀*X .c₁+X .c₀*X .c₂+X .c₁*X .c₂+(X .c₀+X .c₁+X .c₂)*dPoly .d)

private theorem eva1 : aeval p a1Poly = a₁ p := by simp [a1Poly,a₁,evd]
private theorem eva2 : aeval p a2Poly = a₂ p := by simp [a2Poly,a₂,evd]

include hp
private theorem eval_ne (q : R) (h : aeval witness q ≠ 0) : aeval p q ≠ 0 := by
  intro e
  exact h (by rw [hp.eq_zero_of_aeval_eq_zero q e,map_zero])

theorem tuple_digit_ne (e : Digit) : digit p e ≠ 0 := by
  rw [← evd]
  apply eval_ne p hp
  rw [evd]
  cases e <;> norm_num [digit,witness]

theorem tuple_digit_B (e : Digit) : 1 + digit p e ^ 2 ≠ 0 := by
  have h := eval_ne p hp (1 + dPoly e ^ 2) (by
    rw [map_add,map_one,map_pow,evd]
    cases e <;> norm_num [digit,witness])
  rwa [map_add,map_one,map_pow,evd] at h

theorem tuple_simple (e : Digit) : 4*digit p e^3-2*a₂ p*digit p e-a₁ p ≠ 0 := by
  have h := eval_ne p hp (4*dPoly e^3-2*a2Poly*dPoly e-a1Poly) (by
    simp only [map_sub,map_mul,map_pow,map_ofNat,evd,eva1,eva2]
    cases e <;> norm_num [a₁,a₂,digit,witness])
  simpa only [map_sub,map_mul,map_pow,map_ofNat,evd,eva1,eva2] using h

theorem tuple_diagonal (l : Label) (e : Digit) :
    p .del*(Lab l).1*(p .g-1)+p .nu*(1+digit p e^2) ≠ 0 := by
  let b : R := if l = .x then 1 else 0
  have hb (q : Tuple) : aeval q b = (Lab l).1 := by cases l <;> simp [b,Lab]
  have h := eval_ne p hp (X .del*b*(X .g-1)+X .nu*(1+dPoly e^2)) (by
    simp only [map_add,map_sub,map_mul,map_pow,map_one,aeval_X,evd,hb]
    cases l <;> cases e <;> norm_num [Lab,digit,witness])
  simpa only [map_add,map_sub,map_mul,map_pow,map_one,aeval_X,evd,hb] using h

theorem tuple_g_sub_one : p .g - 1 ≠ 0 := by
  have h := eval_ne p hp (X .g-1) (by norm_num [witness])
  rwa [map_sub,aeval_X,map_one] at h

theorem tuple_one_add_g : 1 + p .g ≠ 0 := by
  have h := eval_ne p hp (1+X .g) (by norm_num [witness])
  rwa [map_add,map_one,aeval_X] at h

theorem tuple_one_add_lam : 1 + p .lam ≠ 0 := by
  have h := eval_ne p hp (1+X .lam) (by norm_num [witness])
  rwa [map_add,map_one,aeval_X] at h

theorem tuple_lam_ne_two : p .lam - 2 ≠ 0 := by
  have h := eval_ne p hp (X .lam-2) (by norm_num [witness])
  rwa [map_sub,aeval_X,map_ofNat] at h
end Polynomial
def genericAt (hp : AlgebraicIndependent ℚ p) (l : Label) (e : Digit) :
    Generic (tauField p) (contact p l e) (gRow p) (fRow p) := by
  let S := tauField p
  have two : (2:ℂ) ∈ S := by simp
  let dx : S := ⟨p .del * (Lab l).1,S.mul_mem (tauField_mem p .del (by decide)) (Lab_mem p l).1⟩
  let sign : S := ⟨1-2*(Lab l).2.1,S.sub_mem S.one_mem (S.mul_mem two (Lab_mem p l).2)⟩
  let B : S := ⟨1+digit p e^2,S.add_mem S.one_mem (S.pow_mem (digit_mem p e) 2)⟩
  let ν : S := ⟨p .nu,tauField_mem p .nu (by decide)⟩
  let M : S := ⟨digit p e+digit p e^2,S.add_mem (digit_mem p e) (S.pow_mem (digit_mem p e) 2)⟩
  let G : S := ⟨p .g-1,S.sub_mem (tauField_mem p .g (by decide)) S.one_mem⟩
  refine generic_of_parameters (p .tau) (tau_tr p hp) dx sign B ν M G
    ⟨a₀ p,(poly_coeff_mem p).1⟩ ⟨a₁ p,(poly_coeff_mem p).2.1⟩ ⟨a₂ p,(poly_coeff_mem p).2.2⟩
    ⟨piD p l,piD_mem p l⟩ ⟨piD p .o,piD_mem p .o⟩ ⟨piD p .y,piD_mem p .y⟩
    rfl rfl rfl rfl rfl rfl ?_ ?_ ?_ ?_ rfl rfl
  · exact fun h => (hp.transcendental .nu).ne_zero (congrArg Subtype.val h)
  · intro h
    have hh : 1 - 2*(Lab l).2.1 = 0 := congrArg Subtype.val h
    cases l <;> norm_num [Lab] at hh
  · exact fun h => tuple_g_sub_one p hp (congrArg Subtype.val h)
  · exact fun h => tuple_diagonal p hp l e (congrArg Subtype.val h)

@[simp] theorem genericAt_tau (l : Label) (e : Digit) :
    (genericAt p hp l e).τ = p .tau := rfl

def shapeAt (hp : AlgebraicIndependent ℚ p) (l : Label) (e : Digit) :
    Shape (contact p l e) (gRow p) (fRow p) (p .tau) := by
  have hg : 2 * (gRow p).w = p .lam * (1 + p .g) := by
    change 2 * (p .lam * (1 + p .g) * 2⁻¹) = _
    ring
  have hf : 2 * (fRow p).w = p .lam * p .tau := by
    change 2 * (p .lam * p .tau * 2⁻¹) = _
    ring
  have hbase := mul_ne_zero (mul_ne_zero (hp.transcendental .tau).ne_zero (tuple_digit_B p hp e))
    (tuple_digit_ne p hp e)
  have hg0 := (hp.transcendental .g).ne_zero
  have hn := tuple_lam_ne_two p hp
  cases l
  · refine shape_zero (p .tau) (p .lam) (p .g) ?_ ?_ rfl rfl hg rfl rfl hf ?_ ?_
    · simp [contact,dirA]
    · simp [contact,dirB]
    · simp [contact,piD]
      ring
    · exact mul_ne_zero (mul_ne_zero hbase hg0) (sub_ne_zero.mpr (sub_ne_zero.mp hn).symm)
  · refine shape_one (p .tau) (p .lam) (p .g) (center p) rfl rfl ?_ rfl rfl hg rfl rfl hf ?_ ?_
    · exact mul_inv_cancel₀ (tuple_one_add_lam p hp)
    · simp [contact,piD]
      have hn' := tuple_one_add_g p hp
      field_simp
    · exact mul_ne_zero (mul_ne_zero (mul_ne_zero
        (mul_ne_zero hbase (hp.transcendental .lam).ne_zero)
          (inv_ne_zero (tuple_one_add_lam p hp))) (by norm_num)) hg0
  · refine shape_two (p .tau) (p .lam) (p .g) ?_ ?_ rfl rfl hg rfl rfl hf ?_ ?_
    · simp [contact,dirA]
    · simp [contact,dirB]
    · simp [contact,piD]
    · exact mul_ne_zero hbase hn

@[simp] theorem shapeAt_r (l : Label) (e : Digit) :
    (shapeAt p hp l e).r = tanR l := by
  cases l <;> simp [shapeAt,shape_zero,shape_one,shape_two,tanR,Lab]

@[simp] theorem shapeAt_s (l : Label) (e : Digit) :
    (shapeAt p hp l e).s = tanS l := by
  cases l <;> simp [shapeAt,shape_zero,shape_one,shape_two,tanS,Lab]

include hp in
theorem tuple_reduced_injective (l : Label) (e : Digit) (h u v : ℂ) (hu : h ≠ 0 ∨ u ≠ 0) :
    Function.Injective (reduced (contact p l e) (gRow p) (fRow p) (gBase p) (fBase p)
      (a₀ p) (a₁ p) (a₂ p) (tanR l) (tanS l) h u v) := by
  rw [← shapeAt_r p hp l e, ← shapeAt_s p hp l e]
  apply reduced_injective _ _ _ _ _ (by norm_num) (genericAt p hp l e)
    (shapeAt p hp l e) _ _ _ _ _ _ hu
  · simpa using tan_ne l
  · cases l <;> norm_num [contact,Lab]
  · cases l <;> norm_num [contact,Lab]
  · exact (hp.transcendental .del).ne_zero
  · rfl
  · exact tuple_simple p hp e

#print axioms genericAt
#print axioms shapeAt
#print axioms tuple_reduced_injective

open MvPolynomial in
include hp in
theorem tuple_M_injective : Function.Injective (fun e => digit p e + digit p e ^ 2) := by
  intro i j he
  have hh : dPoly i + dPoly i ^ 2 = dPoly j + dPoly j ^ 2 := by
    apply hp
    simpa only [map_add,map_pow,evd] using he
  have hw := congrArg (aeval witness) hh
  simp only [map_add,map_pow,evd] at hw
  cases i <;> cases j <;> first | rfl | norm_num [digit,witness] at hw

def actualFamily (obs : ContactId → Fin 11 → ℂ) : Family ContactId ℂ :=
  ⟨fun d => contact p d.1 d.2, fun d => tanR d.1, fun d => tanS d.1, gRow p, fRow p,
    gBase p, fBase p, a₀ p, a₁ p, a₂ p, obs⟩

def actualRank (hp : AlgebraicIndependent ℚ p) (obs : ContactId → Fin 11 → ℂ) :
    (actualFamily p obs).RankData (tauField p) where
  two := by norm_num
  data d := genericAt p hp d.1 d.2
  shape d := shapeAt p hp d.1 d.2
  r d := shapeAt_r p hp d.1 d.2
  s d := shapeAt_s p hp d.1 d.2
  nonisotropic d := tan_ne d.1
  hx d := by rcases d with ⟨l,e⟩; cases l <;> norm_num [actualFamily,contact,Lab]
  hy d := by rcases d with ⟨l,e⟩; cases l <;> norm_num [actualFamily,contact,Lab]
  hδ _ := (hp.transcendental .del).ne_zero
  hd _ := rfl
  simple d := tuple_simple p hp d.2

include hp in
theorem actualLabels (obs : ContactId → Fin 11 → ℂ) : (actualFamily p obs).Labels := by
  constructor
  · rintro ⟨l,e⟩
    cases l <;> simp [actualFamily,contact,Lab]
  · rintro ⟨l,i⟩ ⟨m,j⟩ h
    by_cases he : i = j
    · subst j
      cases l <;> cases m <;> simp [actualFamily,contact,Lab] at *
    · exact Or.inr (Or.inr (fun hm => he (tuple_M_injective p hp hm)))

#print axioms actualRank
#print axioms actualLabels
end C2.Transfer
