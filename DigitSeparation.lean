module

public import Mathlib.RingTheory.Algebraic.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
public import Mathlib.Combinatorics.Matroid.Rank.ENat
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra

@[expose] public section
/-! Section 2. Four digits with generic scale and interior width. -/
open scoped IntermediateField.algebraAdjoinAdjoin
open Set
namespace Closing.Analytic.Digits
noncomputable section

/-- Recovering n independent parameters rationally from n other parameters
ensures algebraic independence of the second tuple. -/
theorem rational_recovery {I : Type*} [Finite I] {x y : I → ℝ}
    (hx : AlgebraicIndependent ℚ x)
    (recov : ∀ i, x i ∈ IntermediateField.adjoin ℚ (range y)) :
    AlgebraicIndependent ℚ y := by
  let M := AlgebraicIndependent.matroid ℚ ℝ
  have hxind : M.Indep (range x) := hx.coe_range
  have hs : range x ⊆ M.closure (range y) := by
    rw [show M = AlgebraicIndependent.matroid ℚ ℝ from rfl, AlgebraicIndependent.matroid_closure_eq]
    rintro _ ⟨i, rfl⟩
    change IsAlgebraic (Algebra.adjoin ℚ (range y)) (x i)
    let b : IntermediateField.adjoin ℚ (range y) := ⟨_, recov i⟩
    have hb : IsAlgebraic (Algebra.adjoin ℚ (range y)) b :=
      Algebra.IsAlgebraic.isAlgebraic _
    exact hb.algebraMap (A := ℝ)
  have hl : ENat.card I ≤ M.eRk (range y) := by
    rw [← hx.injective.encard_range, ← hxind.eRk_eq_encard, ← M.eRk_closure_eq (range y)]
    exact M.eRk_mono hs
  have hu : (range y).encard ≤ ENat.card I := by
    simpa only [image_univ, encard_univ] using encard_image_le y univ
  have hyinj : Function.Injective y := by
    apply injOn_univ.mp
    apply (finite_univ (α:=I)).injOn_of_encard_image_eq
    rw [image_univ, encard_univ]
    exact hu.antisymm (hl.trans (M.eRk_le_encard _))
  have hi : M.Indep (range y) :=
    (Matroid.indep_iff_eRk_eq_encard_of_finite (finite_range y)).mpr
      ((M.eRk_le_encard _).antisymm (hu.trans hl))
  exact (algebraicIndependent_subtype_range hyinj).mp hi

theorem tr_over_field {I : Type*} {x : I → ℝ} (hx : AlgebraicIndependent ℚ x)
    {s : Set I} {i : I} (hi : i ∉ s) :
    Transcendental (IntermediateField.adjoin ℚ (x '' s)) (x i) := by
  intro h
  exact hx.transcendental_adjoin hi (h.restrictScalars (Algebra.adjoin ℚ (x '' s)))

#print axioms rational_recovery
#print axioms tr_over_field

abbrev V := Fin 4 → ℝ

def center (x : V) : V := ![x 0, x 1, x 2, -x 0 - x 1 - x 2]

open MvPolynomial in
theorem center_distinct {x : V} (hx : AlgebraicIndependent ℚ x) :
    (∀ i, center x i ≠ 0) ∧ Function.Injective (fun i => (center x i)^2) := by
  let p : Fin 4 → MvPolynomial (Fin 4) ℚ :=
    ![X 0, X 1, X 2, -X 0-X 1-X 2]
  let y : V := ![-13,-9,3,0]
  have hp (t : V) (i) : aeval t (p i) = center t i := by
    fin_cases i <;> simp [p, center]
  have hn (i) : center y i ≠ 0 := by
    fin_cases i <;> norm_num [y, center]
  have hi : Function.Injective (fun i => (center y i)^2) := by
    intro i j h
    fin_cases i <;> fin_cases j <;> first | rfl | norm_num [y, center] at h
  constructor
  · intro i h
    have he : p i = 0 := hx.eq_zero_of_aeval_eq_zero _ (by rw [hp,h])
    apply hn i
    rw [← hp,he,map_zero]
  · intro i j h
    have he : (p i)^2 = (p j)^2 := by
      apply hx
      simp only [map_pow, hp]
      exact h
    apply hi
    change (center y i)^2 = (center y j)^2
    rw [← hp, ← hp, ← map_pow, ← map_pow, he]

def scale (x : V) := center x 3 - center x 0
def mid (x : V) := -center x 0 / scale x
def digit (x : V) (i : Fin 4) := mid x + center x i / scale x
def normalized (x : V) : V := ![digit x 1, digit x 2, (x 3)⁻¹, scale x]

theorem scale_ne {x : V} (hx : AlgebraicIndependent ℚ x) : scale x ≠ 0 := by
  apply sub_ne_zero.mpr
  intro h
  exact (by decide : (3 : Fin 4) ≠ 0) ((center_distinct hx).2 (congrArg (· ^ 2) h))

theorem centered {x : V} (hx : AlgebraicIndependent ℚ x) (i : Fin 4) :
    scale x * (digit x i - mid x) = center x i := by
  simp only [digit, add_sub_cancel_left]
  field_simp [scale_ne hx]

theorem mid_eq (x : V) (h : scale x ≠ 0) :
    mid x = (digit x 1 + digit x 2 + 1) / 4 := by
  unfold digit mid
  field_simp
  simp [scale, center]
  ring

theorem digit_zero (x : V) : digit x 0 = 0 := by
  unfold digit mid
  ring

theorem digit_three {x : V} (hx : AlgebraicIndependent ℚ x) : digit x 3 = 1 := by
  unfold digit mid
  field_simp [scale_ne hx]
  unfold scale
  ring

theorem normalized_independent {x : V} (hx : AlgebraicIndependent ℚ x) :
    AlgebraicIndependent ℚ (normalized x) := by
  apply rational_recovery hx
  let F := IntermediateField.adjoin ℚ (range (normalized x))
  have hv (i : Fin 4) : normalized x i ∈ F :=
    IntermediateField.subset_adjoin ℚ _ (mem_range_self i)
  have h1 : digit x 1 ∈ F := hv 0
  have h2 : digit x 2 ∈ F := hv 1
  have hL : scale x ∈ F := hv 3
  have hm : mid x ∈ F := by
    rw [mid_eq x (scale_ne hx)]
    exact F.div_mem (F.add_mem (F.add_mem h1 h2) F.one_mem)
      (by rw [show (4 : ℝ) = 1 + 1 + 1 + 1 by norm_num];
          exact F.add_mem (F.add_mem (F.add_mem F.one_mem F.one_mem) F.one_mem) F.one_mem)
  have hc (j : Fin 4) (h : digit x j ∈ F) : center x j ∈ F := by
    rw [← centered hx j]
    exact F.mul_mem hL (F.sub_mem h hm)
  intro i
  fin_cases i
  · exact hc 0 (by rw [digit_zero]; exact F.zero_mem)
  · exact hc 1 h1
  · exact hc 2 h2
  · have h3 : (x 3)⁻¹ ∈ F := hv 2
    change x 3 ∈ F; simpa only [inv_inv] using F.inv_mem h3

#print axioms normalized_independent

open Polynomial Module
/-- Distinct double poles give linearly independent evaluations at a
transcendental argument. -/
theorem double_poles {F E I : Type*} [Field F] [Field E] [Algebra F E]
    [Fintype I] [DecidableEq I] (s : I → F) (hs : Function.Injective s)
    (hn : ∀ i, s i ≠ 0) (t : E) (ht : Transcendental F t)
    (m : I → F)
    (h : ∑ i, algebraMap F E (m i) / (1 + algebraMap F E (s i) * t)^2 = 0) :
    ∀ i, m i = 0 := by
  rw [transcendental_iff] at ht
  let A : I → Polynomial F := fun j => (1 + C (s j) * X)^2
  let a : I → E := fun j => (1 + algebraMap F E (s j) * t)^2
  have ha (j : I) : a j ≠ 0 := by
    intro h'
    have hp : A j = 0 := ht _ (by simpa [A, a] using h')
    have := congrArg (Polynomial.eval 0) hp
    simp [A] at this
  let u : Finset I := Finset.univ
  let p : Polynomial F := ∑ i ∈ u, C (m i) * ∏ j ∈ u.erase i, A j
  have hp : p = 0 := by
    apply ht
    suffices aeval t p = (∑ i, algebraMap F E (m i) / a i) * ∏ j, a j by
      rw [this, show (∑ i, algebraMap F E (m i) / a i) = 0 from h, zero_mul]
    rw [Finset.sum_mul]
    simp only [p, map_sum, map_mul, map_prod, aeval_C]
    apply Finset.sum_congr rfl
    intro i hi
    have he (j : I) : aeval t (A j) = a j := by simp [a,A]
    simp only [he]
    rw [← Finset.mul_prod_erase Finset.univ a (Finset.mem_univ i), ← mul_assoc,
        div_mul_cancel₀ _ (ha i)]
  intro i
  let z : F := -1 / s i
  have ze (j : I) : 1 + s j * z = 0 ↔ j = i := by
    dsimp [z]
    rw [← hs.eq_iff]
    constructor
    · intro hh
      field_simp [hn i] at hh
      rw [mul_zero, ← sub_eq_add_neg, sub_eq_zero] at hh; exact hh.symm
    · intro hh
      rw [hh]
      field_simp [hn i]
      ring
  have hz := congrArg (aeval z) hp
  simp only [p,A,map_zero,map_sum,map_mul,map_prod,map_pow,map_add,map_one,aeval_C,
    aeval_X, Algebra.algebraMap_self_apply] at hz
  rw [Finset.sum_eq_single i] at hz
  · refine (mul_eq_zero.mp hz).resolve_right (Finset.prod_ne_zero_iff.mpr ?_)
    intro j hj
    exact pow_ne_zero _ (mt (ze j).mp (Finset.ne_of_mem_erase hj))
  · intro j hj hne
    have hji := Finset.mem_erase_of_ne_of_mem hne.symm (Finset.mem_univ i)
    rw [Finset.prod_eq_zero hji (by simp [(ze i).mpr rfl]), mul_zero]
  · intro hi
    exact (hi (Finset.mem_univ i)).elim


/-- The scale L is chosen after the normalized digit and width parameters.
E contains the normalized digits and F also contains the middle width. -/
structure Data where
  c : V
  Λ : ℝ
  L : ℝ
  m : ℝ
  cm : m = (c 1 + c 2 + 1) / 4
  c0 : c 0 = 0
  c3 : c 3 = 1
  inj : Function.Injective c
  nz : ∀ i, c i - m ≠ 0
  sep : Function.Injective (fun i => (c i - m)^2)
  E : Subfield ℝ
  F : Subfield ℝ
  chain : E ≤ F
  cE : ∀ i, c i ∈ E
  ΛF : Λ ∈ F
  ΛE : Λ ∉ E
  tr : Transcendental F L

namespace Data
variable (a : Data)

def κ (i : Fin 4) : ℝ :=
  ((a.L * (a.c i - a.m)) * (1 + (a.L * (a.c i - a.m))^2)^2)⁻¹
def width : V := ![1, a.Λ, a.Λ, 1]
def columns : Fin 3 → V := ![fun _ => 1, a.c, a.κ]
def N₀ := Submodule.span ℝ (Set.range a.columns)

theorem pole_relation (q : V) (hq : ∀ j, q j ∈ a.F)
    (hz : ∑ i, q i * a.κ i = 0) : ∀ i, q i = 0 := by
  have hc (j) : a.c j ∈ a.F := a.chain (a.cE j)
  have hm : a.m ∈ a.F := by
    rw [a.cm]
    exact a.F.div_mem (a.F.add_mem (a.F.add_mem (hc 1) (hc 2)) a.F.one_mem)
      (by rw [show (4 : ℝ) = 1 + 1 + 1 + 1 by norm_num]; exact a.F.add_mem (a.F.add_mem (a.F.add_mem a.F.one_mem a.F.one_mem) a.F.one_mem) a.F.one_mem)
  let d (j) : a.F := ⟨a.c j - a.m, a.F.sub_mem (hc j) hm⟩
  let s (j) : a.F := (d j)^2
  let b (j) : a.F := ⟨q j, hq j⟩ / d j
  have hs (j) : (s j : ℝ) = (a.c j - a.m)^2 := by simp [s,d]
  have hb (j) : (b j : ℝ) = q j / (a.c j - a.m) := by simp [b,d]
  have hin : Function.Injective s := by
    intro i j h
    apply a.sep
    change (a.c i - a.m)^2 = (a.c j - a.m)^2
    rw [← hs i, ← hs j, h]
  have hn (i) : s i ≠ 0 := by
    intro h
    apply pow_ne_zero 2 (a.nz i)
    rw [← hs, h]
    exact a.F.coe_zero
  have h : ∑ i, algebraMap a.F ℝ (b i) / (1 + algebraMap a.F ℝ (s i) * a.L^2)^2 = 0 := by
    calc
      _ = ∑ i, a.L * (q i * a.κ i) := by
        apply Finset.sum_congr rfl
        intro i _
        change (b i : ℝ) / (1 + (s i : ℝ) * a.L^2)^2 = _
        rw [hs,hb]
        unfold κ
        rw [mul_pow a.L, mul_comm (a.L^2)]
        simp only [div_eq_mul_inv, mul_inv]
        have ht := a.tr.ne_zero
        field_simp
      _ = 0 := by rw [← Finset.mul_sum, hz, mul_zero]
  have ht : Transcendental a.F (a.L^2) := a.tr.pow (by decide)
  have hb0 := double_poles s hin hn (a.L^2) ht b h
  intro i
  have eq : q i / (a.c i - a.m) = 0 := by rw [← hb,hb0]; exact a.F.coe_zero
  exact (div_eq_zero_iff.mp eq).resolve_right (a.nz i)

def diff (y : V) (i : Fin 4) : ℝ := y i - y 0 - (y 3 - y 0) * a.c i

theorem rel (x y : ℝ) (hx : x ∈ a.F) (hy : y ∈ a.F)
    (h : x * a.diff a.κ 1 + y * a.diff a.κ 2 = 0) : x = 0 ∧ y = 0 := by
  let q : V := ![x*(a.c 1-1)+y*(a.c 2-1),x,y,-(x*a.c 1+y*a.c 2)]
  have hc (j) : a.c j ∈ a.F := a.chain (a.cE j)
  have hq (j) : q j ∈ a.F := by
    fin_cases j
    · exact a.F.add_mem (a.F.mul_mem hx (a.F.sub_mem (hc 1) a.F.one_mem))
        (a.F.mul_mem hy (a.F.sub_mem (hc 2) a.F.one_mem))
    · exact hx
    · exact hy
    · exact a.F.neg_mem (a.F.add_mem (a.F.mul_mem hx (hc 1)) (a.F.mul_mem hy (hc 2)))
  have hz : ∑ i, q i * a.κ i = 0 := by
    rw [Fin.sum_univ_four]
    change (x*(a.c 1-1)+y*(a.c 2-1)) * a.κ 0 + x * a.κ 1 + y * a.κ 2 +
      -(x*a.c 1+y*a.c 2) * a.κ 3 = 0
    rw [← h]
    unfold diff
    ring
  exact ⟨a.pole_relation q hq hz 1, a.pole_relation q hq hz 2⟩

theorem columns_sum (b : Fin 3 → ℝ) (v : V) (h : ∑ i, b i • a.columns i = v) :
    ∀ j, v j = b 0 + b 1 * a.c j + b 2 * a.κ j := by
  intro j
  rw [Fin.sum_univ_three] at h
  have e := (congrFun h j).symm
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at e
  change v j = b 0 * 1 + b 1 * a.c j + b 2 * a.κ j at e
  simpa only [mul_one] using e

theorem columns_diff (b : Fin 3 → ℝ) (v : V) (h : ∑ i, b i • a.columns i = v) :
    ∀ j, a.diff v j = b 2 * a.diff a.κ j := by
  intro j
  simp only [diff, a.columns_sum b v h, a.c0, a.c3]
  ring

theorem independent : LinearIndependent ℝ a.columns := by
  rw [Fintype.linearIndependent_iff]
  intro b h i
  have hd : a.diff a.κ 1 ≠ 0 := by
    intro hh
    exact one_ne_zero (a.rel 1 0 a.F.one_mem a.F.zero_mem (by simp [hh])).1
  have hb : b 2 = 0 := by
    apply (mul_eq_zero.mp ?_).resolve_right hd
    rw [← a.columns_diff b 0 h]
    simp [diff]
  have h0 := a.columns_sum b 0 h 0
  have h3 := a.columns_sum b 0 h 3
  simp only [a.c0, a.c3, hb, Pi.zero_apply, mul_zero, mul_one, zero_mul, add_zero] at h0 h3
  fin_cases i
  · exact h0.symm
  · simpa [← h0] using h3.symm
  · exact hb

theorem affine {v : V} (hv : ∀ i, v i ∈ a.F) (h : v ∈ a.N₀) :
    a.diff v 1 = 0 ∧ a.diff v 2 = 0 := by
  obtain ⟨b,hb⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp h
  have hd (i) : a.diff v i ∈ a.F :=
    a.F.sub_mem (a.F.sub_mem (hv i) (hv 0))
      (a.F.mul_mem (a.F.sub_mem (hv 3) (hv 0)) (a.chain (a.cE i)))
  have e := a.rel (a.diff v 2) (-(a.diff v 1)) (hd 2) (a.F.neg_mem (hd 1)) (by
    rw [a.columns_diff b v hb, a.columns_diff b v hb]; ring)
  exact ⟨neg_eq_zero.mp e.2,e.1⟩

theorem codimension : finrank ℝ (V ⧸ a.N₀) = 1 := by
  have h := a.N₀.finrank_quotient_add_finrank
  have he : finrank ℝ a.N₀ = 3 := by
    unfold N₀
    rw [finrank_span_eq_card a.independent, Fintype.card_fin]
  rw [he, finrank_pi, Fintype.card_fin] at h
  omega

theorem no_coordinate (i : Fin 4) : Pi.single i (1 : ℝ) ∉ a.N₀ := by
  intro h
  have he := a.affine (v:=Pi.single i (1 : ℝ)) (by
    intro j; rw [Pi.single_apply]; split
    · exact a.F.one_mem
    · exact a.F.zero_mem) h
  have h01 : a.c 1 ≠ 0 := a.c0 ▸ a.inj.ne (by decide : (1 : Fin 4) ≠ 0)
  have h31 : a.c 1 ≠ 1 := a.c3 ▸ a.inj.ne (by decide : (1 : Fin 4) ≠ 3)
  fin_cases i <;> norm_num [diff,Pi.single_apply] at he
  · exact h31 (by linarith [he.1])
  · exact h01 he.1

theorem separation (D : V) (hD : ∀ i, D i ∈ a.E)
    (h : (fun i => a.width i * D i) ∈ a.N₀) : D = 0 := by
  have hw (i) : a.width i ∈ a.F := by
    fin_cases i
    · exact a.F.one_mem
    · exact a.ΛF
    · exact a.ΛF
    · exact a.F.one_mem
  obtain ⟨h1,h2⟩ := a.affine (v := fun i => a.width i * D i)
    (fun i => a.F.mul_mem (hw i) (a.chain (hD i))) h
  change a.Λ * D 1 - 1 * D 0 - (1 * D 3 - 1 * D 0) * a.c 1 = 0 at h1
  change a.Λ * D 2 - 1 * D 0 - (1 * D 3 - 1 * D 0) * a.c 2 = 0 at h2
  simp only [one_mul] at h1 h2
  have vanish (i : Fin 4) (hc : a.Λ * D i - D 0 - (D 3 - D 0) * a.c i = 0) :
      D i = 0 := by
    by_contra hn
    apply a.ΛE
    have ht : a.Λ = ((D 3 - D 0) * a.c i + D 0) / D i := by
      apply (eq_div_iff hn).mpr
      linarith
    rw [ht]
    exact a.E.div_mem (a.E.add_mem (a.E.mul_mem (a.E.sub_mem (hD 3) (hD 0)) (a.cE i))
      (hD 0)) (hD i)
  have e1 := vanish 1 h1
  have e2 := vanish 2 h2
  rw [e1, mul_zero] at h1
  rw [e2, mul_zero] at h2
  have e : D 3 - D 0 = 0 := by
    have hh : (D 3 - D 0) * (a.c 1 - a.c 2) = 0 := by rw [mul_sub]; linarith
    exact (mul_eq_zero.mp hh).resolve_right (sub_ne_zero.mpr (a.inj.ne (by decide)))
  rw [e, zero_mul] at h1
  have e0 : D 0 = 0 := by linarith
  have e3 : D 3 = 0 := by linarith
  funext i
  fin_cases i
  · exact e0
  · exact e1
  · exact e2
  · exact e3

/-- Section 2, Lemma 2.1, for the normalized free parameters. -/
theorem lemma_2_1 :
    finrank ℝ (V ⧸ a.N₀) = 1 ∧
    (∀ i : Fin 4, Pi.single i (1 : ℝ) ∉ a.N₀) ∧
    (∀ (D : V) (i j : Fin 4 → Fin 4), (∀ e, D e = a.c (i e) - a.c (j e)) →
      (fun e => a.width e * D e) ∈ a.N₀ → D = 0) := by
  refine ⟨a.codimension, a.no_coordinate, ?_⟩
  intro D i j hD
  apply a.separation
  intro e
  rw [hD]
  exact a.E.sub_mem (a.cE _) (a.cE _)

#print axioms double_poles

end Data

/-- The parameters as chosen in Section 2. The first three entries are
C₀, C₁, C₂ and the last one is λ₀. The transformed tuple is
(c₁,c₂,Λ,L). -/
def ofIndependent {x : V} (hx : AlgebraicIndependent ℚ x) : Data := by
  let y := normalized x
  let s : Set (Fin 4) := {0,1}
  let t : Set (Fin 4) := {0,1,2}
  let K := IntermediateField.adjoin ℚ (y '' s)
  let H := IntermediateField.adjoin ℚ (y '' t)
  have hy : AlgebraicIndependent ℚ y := normalized_independent hx
  have ht : Transcendental H (y 3) :=
    tr_over_field hy (s:=t) (show (3 : Fin 4) ∉ t by simp [t])
  have hs : Transcendental K (y 2) :=
    tr_over_field hy (s:=s) (show (2 : Fin 4) ∉ s by simp [s])
  have hinj : Function.Injective (fun i => (digit x i - mid x)^2) := by
    intro i j he
    change (digit x i - mid x)^2 = (digit x j - mid x)^2 at he
    apply (center_distinct hx).2
    change (center x i)^2 = (center x j)^2
    rw [← centered hx i, ← centered hx j, mul_pow, mul_pow, he]
  refine {
    c := digit x
    Λ := (x 3)⁻¹
    L := scale x
    m := mid x
    cm := mid_eq x (scale_ne hx)
    c0 := digit_zero x
    c3 := digit_three hx
    inj := ?_
    nz := ?_
    sep := hinj
    E := K.toSubfield
    F := H.toSubfield
    chain := ?_
    cE := ?_
    ΛF := ?_
    ΛE := ?_
    tr := ht }
  · intro i j h
    apply hinj
    simp only [h]
  · intro i h
    apply (center_distinct hx).1 i
    rw [← centered hx i, h, mul_zero]
  · have hst : s ⊆ t := by
      intro i hi
      simp only [s,mem_insert_iff,mem_singleton_iff] at hi
      rcases hi with rfl | rfl <;> simp [t]
    exact IntermediateField.adjoin.mono ℚ _ _ (image_mono hst)
  · have hm (i : Fin 4) (hi : i ∈ s) : y i ∈ K :=
      IntermediateField.subset_adjoin ℚ _ (mem_image_of_mem y hi)
    intro i
    change digit x i ∈ K
    fin_cases i
    · rw [show (⟨0,by decide⟩ : Fin 4) = 0 from rfl, digit_zero]; exact K.zero_mem
    · exact hm 0 (by simp [s])
    · exact hm 1 (by simp [s])
    · change digit x 3 ∈ K
      rw [digit_three hx]; exact K.one_mem
  · change y 2 ∈ H
    exact IntermediateField.subset_adjoin ℚ _ (mem_image_of_mem y (by simp [t]))
  · intro h
    exact hs (isAlgebraic_algebraMap (⟨y 2,h⟩ : K))

def width (x : V) : V := ![1, (x 3)⁻¹, (x 3)⁻¹, 1]

def kappa (x : V) (i : Fin 4) : ℝ :=
  (center x i * (1 + center x i ^ 2)^2)⁻¹

def N₀ (x : V) := Submodule.span ℝ
  (Set.range (![fun _ => (1 : ℝ), digit x, kappa x] : Fin 3 → V))

/-- Lemma 2.1 under the sole assumption of algebraic independence of the
original four free parameters. -/
theorem lemma_2_1 {x : V} (hx : AlgebraicIndependent ℚ x) :
    finrank ℝ (V ⧸ N₀ x) = 1 ∧
    (∀ i : Fin 4, Pi.single i (1 : ℝ) ∉ N₀ x) ∧
    (∀ (D : V) (i j : Fin 4 → Fin 4), (∀ e, D e = digit x (i e) - digit x (j e)) →
      (fun e => width x e * D e) ∈ N₀ x → D = 0) := by
  have hk : (ofIndependent hx).κ = kappa x := by
    funext i
    change ((scale x * (digit x i - mid x)) * (1 + (scale x * (digit x i - mid x))^2)^2)⁻¹
      = kappa x i
    rw [centered hx i]
    rfl
  have hn : (ofIndependent hx).N₀ = N₀ x := by
    unfold Data.N₀ Data.columns
    rw [hk]
    rfl
  rw [← hn]
  exact (ofIndependent hx).lemma_2_1

#print axioms lemma_2_1
end
end Closing.Analytic.Digits
