module

public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Positivity

@[expose] public section
open scoped NNReal

/-! Section 5.2. Four old links, three internal triples, and fixed
external data. We use weights 1, 1/2, 1/4. The row estimate derived
from the two 5/4 slope bounds permits a residual Lipschitz constant
of 1/64 in the ordinary maximum norm. -/
noncomputable section
namespace Closing.LinkRound
open Metric

abbrev Chain (E : Type*) := Fin 3 → E
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def scale (x : Chain E) : Chain E := fun i => ((2:ℝ)^i.val)⁻¹ • x i
def unscale (x : Chain E) : Chain E := fun i => (2:ℝ)^i.val • x i

@[simp] theorem scale_unscale (x : Chain E) : scale (unscale x) = x := by
  funext i
  simp [scale,unscale,smul_smul]

@[simp] theorem unscale_scale (x : Chain E) : unscale (scale x) = x := by
  funext i
  simp [scale,unscale,smul_smul]

private theorem scale_sub (x y : Chain E) : scale x - scale y = scale (x-y) := by
  ext i
  simp [scale,smul_sub]

private theorem scale_norm (x : Chain E) (i : Fin 3) :
    ‖scale x i‖ = ((2:ℝ)^i.val)⁻¹ * ‖x i‖ := by
  rw [scale,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity)]

private theorem weight_bounds (x : Chain E) :
    ‖x 0‖ ≤ ‖scale x‖ ∧ ‖x 1‖ ≤ 2 * ‖scale x‖ ∧ ‖x 2‖ ≤ 4 * ‖scale x‖ := by
  have h (i : Fin 3) := norm_le_pi_norm (scale x) i
  have h₀ := h 0
  have h₁ := h 1
  have h₂ := h 2
  norm_num [scale_norm] at h₀ h₁ h₂
  exact ⟨h₀, by linarith, by linarith⟩

private theorem scale_le (x : Chain E) : ‖scale x‖ ≤ ‖x‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr
  intro i
  have h := norm_le_pi_norm x i
  rw [scale_norm]
  exact (mul_le_of_le_one_left (norm_nonneg _) (by fin_cases i <;> norm_num)).trans h

private theorem le_scale (x : Chain E) : ‖x‖ ≤ 4 * ‖scale x‖ := by
  obtain ⟨h₀,h₁,h₂⟩ := weight_bounds x
  apply (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ 4 * ‖scale x‖)).mpr
  intro i
  have := norm_nonneg (scale x)
  fin_cases i <;> norm_num <;> linarith

theorem scale_dist (x y : Chain E) : dist (scale x) (scale y) ≤ dist x y := by
  rw [dist_eq_norm,dist_eq_norm,scale_sub]
  exact scale_le _

theorem dist_scale (x y : Chain E) : dist x y ≤ 4 * dist (scale x) (scale y) := by
  rw [dist_eq_norm,dist_eq_norm,scale_sub]
  exact le_scale _

/-- In row i, the leading variation is the scalar coming from the previous
row. The first row has no leading variation because X₀ is prescribed. -/
def Rows (H : Chain E → Chain E) (s : Set (Chain E)) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s,
    ‖(H x - H y) 0‖ ≤ (1/64:ℝ) * ‖x-y‖ ∧
    ‖(H x - H y) 1‖ ≤ (25/16:ℝ) * ‖(x-y) 0‖ + (1/64:ℝ) * ‖x-y‖ ∧
    ‖(H x - H y) 2‖ ≤ (25/16:ℝ) * ‖(x-y) 1‖ + (1/64:ℝ) * ‖x-y‖

variable {H : Chain E → Chain E} {s : Set (Chain E)}

theorem Rows.contract (h : Rows H s) {x y : Chain E} (hx : x ∈ s) (hy : y ∈ s) :
    dist (scale (H x)) (scale (H y)) ≤ (7/8:ℝ) * dist (scale x) (scale y) := by
  rw [dist_eq_norm,dist_eq_norm,scale_sub,scale_sub]
  obtain ⟨h₀,h₁,h₂⟩ := h x hx y hy
  obtain ⟨g₀,g₁,_⟩ := weight_bounds (x-y)
  have hd := le_scale (x-y)
  have hn := norm_nonneg (scale (x-y))
  apply (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ 7/8 * ‖scale (x-y)‖)).mpr
  intro i
  rw [scale_norm]
  simp only [Pi.sub_apply] at h₀ h₁ h₂ g₀ g₁
  fin_cases i <;> norm_num <;> linarith

theorem Rows.unique (h : Rows H s) {x y : Chain E} (hx : x ∈ s) (hy : y ∈ s)
    (hfx : H x = x) (hfy : H y = y) : x = y := by
  have hc := h.contract hx hy
  rw [hfx,hfy] at hc
  apply dist_le_zero.mp
  linarith [dist_scale x y]

theorem Rows.residual (h : Rows H s) {x y : Chain E} (hx : x ∈ s) (hy : y ∈ s)
    (hfx : H x = x) : dist x y ≤ 32 * dist (H y) y := by
  have hc := h.contract hx hy
  rw [hfx] at hc
  linarith [dist_scale x y, dist_triangle (scale x) (scale (H y)) (scale y), scale_dist (H y) y]

variable [CompleteSpace E]

/-- A comparison chain with enough margin produces a solution. Uniqueness
extends to the full domain s, without a convexity hypothesis on s. -/
theorem solve (h : Rows H s) (c : Chain E) {R : ℝ} (hr : 0 ≤ R)
    (margin : closedBall c (4*R) ⊆ s) (error : dist (H c) c ≤ R/8) :
    ∃ x ∈ s, H x = x ∧ dist x c ≤ 32 * dist (H c) c ∧
      ∀ y ∈ s, H y = y → y = x := by
  let D := closedBall (scale c) R
  let T := fun x => scale (H (unscale x))
  have hc : c ∈ s := margin (mem_closedBall_self (by positivity))
  have hs (x) (hx : x ∈ D) : unscale x ∈ s := by
    apply margin
    rw [mem_closedBall]
    have hb := dist_scale (unscale x) c
    rw [scale_unscale] at hb
    exact hb.trans (mul_le_mul_of_nonneg_left (mem_closedBall.mp hx) (by norm_num))
  have ht (x) (hx : x ∈ D) (y) (hy : y ∈ D) : dist (T x) (T y) ≤ 7/8 * dist x y := by
    have hxy := h.contract (hs x hx) (hs y hy)
    rw [scale_unscale,scale_unscale] at hxy
    exact hxy
  have hmap : Set.MapsTo T D D := by
    intro x hx
    have ht' := ht x hx (scale c) (mem_closedBall_self hr)
    have he : dist (T (scale c)) (scale c) ≤ R/8 := by
      unfold T
      rw [unscale_scale]
      exact (scale_dist _ _).trans error
    change dist (T x) (scale c) ≤ R
    linarith [dist_triangle (T x) (T (scale c)) (scale c), mem_closedBall.mp hx]
  let k : ℝ≥0 := ⟨7/8, by norm_num⟩
  have hcon : ContractingWith k (hmap.restrict T D D) := by
    refine ⟨show (7/8:ℝ) < 1 by norm_num, lipschitzWith_iff_dist_le_mul.mpr ?_⟩
    intro x y
    exact ht x.val x.property y.val y.property
  obtain ⟨x,hx,hfix,_⟩ := ContractingWith.exists_fixedPoint' isClosed_closedBall.isComplete hmap hcon
    (mem_closedBall_self hr) (edist_ne_top _ _)
  have hf : H (unscale x) = unscale x := by
    have h' : scale (H (unscale x)) = x := hfix
    exact (unscale_scale _).symm.trans (congrArg unscale h')
  exact ⟨unscale x,hs x hx,hf,h.residual (hs x hx) hc hf,
    fun y hy hfy => h.unique hy (hs x hx) hfy hf⟩

#print axioms solve
end Closing.LinkRound

