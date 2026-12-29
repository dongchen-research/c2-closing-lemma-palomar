module

public import ClosingVerification.TuningLink
public import Mathlib.LinearAlgebra.Matrix.Notation

@[expose] public section
/-! The matching equations in Section 5.2. The old scalar functions,
the two stable outputs and the three passage cells can live on different
domains. We use Lipschitz bounds separately on these domains. -/
noncomputable section
namespace Closing.LinkRound

abbrev Triple (S U : Type*) := ℝ × S × U
abbrev Inside (S U : Type*) := Chain (Triple S U)

variable {S U A B : Type*}
variable [NormedAddCommGroup S] [NormedAddCommGroup U] [NormedSpace ℝ S] [NormedSpace ℝ U]
variable [MetricSpace A] [MetricSpace B]

/-- Given boundary data (X₀,s₀,u₃), form all four old-link triples from
the internal (Xᵢ₊₁,sᵢ₊₁,uᵢ). -/
def arg (z : Triple S U) (w : Inside S U) : Fin 4 → Triple S U :=
  ![(z.1,z.2.1,(w 0).2.2),
    ((w 0).1,(w 0).2.1,(w 1).2.2),
    ((w 1).1,(w 1).2.1,(w 2).2.2),
    ((w 2).1,(w 2).2.1,z.2.2)]

structure Data (S U A B : Type*) where
  link : Fin 4 → Set (Triple S U)
  cell : Fin 3 → Set (ℝ × B × A)
  F : Fin 4 → Triple S U → ℝ
  L : Fin 4 → Triple S U → A
  R : Fin 4 → Triple S U → B
  C : Fin 3 → ℝ × B × A → Triple S U

namespace Data
variable (d : Data S U A B)

def input (z : Triple S U) (x : Inside S U) (i : Fin 3) :=
  (d.F i.castSucc (arg z x i.castSucc), d.R i.castSucc (arg z x i.castSucc),
    d.L i.succ (arg z x i.succ))

def H (z : Triple S U) (x : Inside S U) : Inside S U :=
  fun i => d.C i (d.input z x i)

def domain (z : Triple S U) : Set (Inside S U) :=
  {x | (∀ j, arg z x j ∈ d.link j) ∧ (∀ i, d.input z x i ∈ d.cell i)}

/-- Finite-difference hypotheses on the individual functions. The allowance
1/256 covers the small end dependence and the cell derivative errors. -/
structure Bounds : Prop where
  old : ∀ j, ∀ x ∈ d.link j, ∀ y ∈ d.link j,
    dist (d.F j x) (d.F j y) ≤ 5/4 * dist x.1 y.1 + 1/256 * dist x y ∧
    dist (d.L j x) (d.L j y) ≤ dist x y ∧ dist (d.R j x) (d.R j y) ≤ dist x y
  pass : ∀ i, ∀ x ∈ d.cell i, ∀ y ∈ d.cell i,
    dist (d.C i x) (d.C i y) ≤ 5/4 * dist x.1 y.1 +
      1/256 * max (dist x.2.1 y.2.1) (dist x.2.2 y.2.2)

variable {d} {z t : Triple S U} {x y : Inside S U}

omit [NormedSpace ℝ S] [NormedSpace ℝ U] in
private theorem bounds (x y : Inside S U) (i : Fin 3) :
    dist (x i) (y i) ≤ dist x y := by
  rw [dist_eq_norm,dist_eq_norm]
  exact norm_le_pi_norm (x-y) i

omit [NormedSpace ℝ S] [NormedSpace ℝ U] in
private theorem proj (z t : Triple S U) :
    dist z.1 t.1 ≤ dist z t ∧
    dist z.2.1 t.2.1 ≤ dist z t ∧ dist z.2.2 t.2.2 ≤ dist z t := by
  simp only [Prod.dist_eq]
  exact ⟨le_max_left _ _,(le_max_left _ _).trans (le_max_right _ _),
    (le_max_right _ _).trans (le_max_right _ _)⟩

omit [NormedSpace ℝ S] [NormedSpace ℝ U] in
theorem arg_le (z t : Triple S U) (x y : Inside S U) (j : Fin 4) :
    dist (arg z x j) (arg t y j) ≤ max (dist z t) (dist x y) := by
  let c := max (dist z t) (dist x y)
  have hz : dist z t ≤ c := le_max_left _ _
  have hw (i : Fin 3) : dist (x i) (y i) ≤ c := (bounds x y i).trans (le_max_right _ _)
  have hf (i : Fin 3) : dist (x i).1 (y i).1 ≤ c := (proj _ _).1.trans (hw i)
  have hs (i : Fin 3) : dist (x i).2.1 (y i).2.1 ≤ c := (proj _ _).2.1.trans (hw i)
  have hu (i : Fin 3) : dist (x i).2.2 (y i).2.2 ≤ c := (proj _ _).2.2.trans (hw i)
  rw [Prod.dist_eq,Prod.dist_eq,max_le_iff,max_le_iff]
  fin_cases j
  · exact ⟨(proj z t).1.trans hz,(proj z t).2.1.trans hz,hu 0⟩
  · exact ⟨hf 0,hs 0,hu 1⟩
  · exact ⟨hf 1,hs 1,hu 2⟩
  · exact ⟨hf 2,hs 2,(proj z t).2.2.trans hz⟩

omit [NormedSpace ℝ S] [NormedSpace ℝ U] in
theorem Bounds.row (h : d.Bounds) (hx : x ∈ d.domain z) (hy : y ∈ d.domain t) (i : Fin 3) :
    dist (d.H z x i) (d.H t y i) ≤
      25/16 * dist (arg z x i.castSucc).1 (arg t y i.castSucc).1 +
      1/64 * (dist x y + dist z t) := by
  have hp := h.pass i _ (hx.2 i) _ (hy.2 i)
  have h₀ := h.old i.castSucc _ (hx.1 _) _ (hy.1 _)
  have h₁ := h.old i.succ _ (hx.1 _) _ (hy.1 _)
  have hm (j : Fin 4) : dist (arg z x j) (arg t y j) ≤ dist x y + dist z t :=
    (arg_le z t x y j).trans (max_le (le_add_of_nonneg_left dist_nonneg)
      (le_add_of_nonneg_right dist_nonneg))
  have hm' := max_le (h₀.2.2.trans (hm i.castSucc)) (h₁.2.1.trans (hm i.succ))
  unfold H
  apply hp.trans
  simp only [input]
  linarith only [h₀.1,hm i.castSucc,hm',dist_nonneg (x := x) (y := y),
    dist_nonneg (x := z) (y := t)]

omit [NormedSpace ℝ S] [NormedSpace ℝ U] in
theorem Bounds.rows (h : d.Bounds) (z : Triple S U) : Rows (d.H z) (d.domain z) := by
  intro x hx y hy
  have hp (i : Fin 3) := h.row hx hy i
  have h₀ := hp 0
  have h₁ := hp 1
  have h₂ := hp 2
  change dist _ _ ≤ 25/16 * dist z.1 z.1 + _ at h₀
  change dist _ _ ≤ 25/16 * dist (x 0).1 (y 0).1 + _ at h₁
  change dist _ _ ≤ 25/16 * dist (x 1).1 (y 1).1 + _ at h₂
  simp only [dist_self,mul_zero,zero_add,add_zero] at h₀ h₁ h₂
  simp only [Pi.sub_apply, ← dist_eq_norm]
  exact ⟨h₀,h₁.trans (add_le_add_left (mul_le_mul_of_nonneg_left (proj _ _).1 (by norm_num)) _),
    h₂.trans (add_le_add_left (mul_le_mul_of_nonneg_left (proj _ _).1 (by norm_num)) _)⟩

/-- Existence and uniqueness of the matching chain, for each given set of
boundary data and each comparison chain satisfying the margin estimates. -/
theorem match_unique [CompleteSpace S] [CompleteSpace U] (h : d.Bounds) (z : Triple S U)
    (c : Inside S U) {r : ℝ} (hr : 0 ≤ r)
    (margin : Metric.closedBall c (4*r) ⊆ d.domain z)
    (error : dist (d.H z c) c ≤ r/8) :
    ∃ x ∈ d.domain z, d.H z x = x ∧ dist x c ≤ 32 * dist (d.H z c) c ∧
      ∀ y ∈ d.domain z, d.H z y = y → y = x :=
  solve (h.rows z) c hr margin error

omit [NormedSpace ℝ S] [NormedSpace ℝ U] in
theorem Bounds.boundary (h : d.Bounds) (hx : x ∈ d.domain z) (hy : y ∈ d.domain t)
    (fx : d.H z x = x) (fy : d.H t y = y) :
    dist x y ≤ 6 * dist z t := by
  have hp (i : Fin 3) := h.row hx hy i
  have h₀ := hp 0
  have h₁ := hp 1
  have h₂ := hp 2
  rw [fx,fy] at h₀ h₁ h₂
  change dist _ _ ≤ 25/16 * dist z.1 t.1 + _ at h₀
  change dist _ _ ≤ 25/16 * dist (x 0).1 (y 0).1 + _ at h₁
  change dist _ _ ≤ 25/16 * dist (x 1).1 (y 1).1 + _ at h₂
  have h₃ : dist x y ≤ 5 * dist z t + dist x y / 8 := by
    conv_lhs => rw [dist_eq_norm]
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr ?_
    intro i
    rw [Pi.sub_apply,← dist_eq_norm]
    have p₀ := (proj z t).1
    have p₁ := (proj (x 0) (y 0)).1
    have p₂ := (proj (x 1) (y 1)).1
    have hxy : 0 ≤ dist x y := dist_nonneg
    have hzt : 0 ≤ dist z t := dist_nonneg
    fin_cases i <;> norm_num <;> linarith
  linarith [dist_nonneg (x := z) (y := t)]

omit [NormedSpace ℝ S] [NormedSpace ℝ U] in
theorem Bounds.sublink (h : d.Bounds) (hx : x ∈ d.domain z) (hy : y ∈ d.domain t)
    (fx : d.H z x = x) (fy : d.H t y = y) (i : Fin 4) :
    dist (arg z x i) (arg t y i) ≤ 6 * dist z t :=
  (arg_le z t x y i).trans (max_le (by linarith [dist_nonneg (x := z) (y := t)])
    (h.boundary hx hy fx fy))

#print axioms match_unique
#print axioms Bounds.sublink
end Data
end Closing.LinkRound

