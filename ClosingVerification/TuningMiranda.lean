module

public import ClosingVerification.TuningGrid
public import Mathlib.Topology.TietzeExtension
public import Mathlib.Topology.MetricSpace.ProperSpace.Real
public import Mathlib.Topology.Order.Compact
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

@[expose] public section
/-! The planar intermediate value theorem on a rectangle, obtained by
applying the discrete result to the signs of the two components. -/
noncomputable section
namespace Closing.Tuning

abbrev Point := ℝ × ℝ

def box (a b : ℝ) : Set Point := Set.Icc (-a,-b) (a,b)

variable {a b : ℝ}

theorem mem_box {p : Point} : p ∈ box a b ↔
    (-a ≤ p.1 ∧ -b ≤ p.2) ∧ (p.1 ≤ a ∧ p.2 ≤ b) := Iff.rfl

theorem box_nonempty (ha : 0 < a) (hb : 0 < b) : (box a b).Nonempty :=
  ⟨(0,0),⟨neg_nonpos.mpr ha.le,neg_nonpos.mpr hb.le⟩,ha.le,hb.le⟩

theorem box_compact (a b : ℝ) : IsCompact (box a b) := isCompact_Icc

theorem box_closed (a b : ℝ) : IsClosed (box a b) := isClosed_Icc

private def color (x : ℝ) : ℤ := if x ≤ 0 then 1 else 0

private theorem color_eq {x y e : ℝ} (hx : e ≤ |x|) (hy : dist x y < e) :
    color x = color y := by
  rw [Real.dist_eq, abs_lt] at hy
  by_cases h : x ≤ 0
  · rw [abs_of_nonpos h] at hx
    have h' : y ≤ 0 := by linarith
    simp [color,h,h']
  · rw [abs_of_pos (not_le.mp h)] at hx
    have h' : ¬ y ≤ 0 := by linarith
    simp [color,h,h']

private theorem mesh {n : ℕ} (ha : 0 < a) (hn : 0 < (n:ℝ)) {δ : ℝ}
    (hδ : 2*a < δ*(n:ℝ)) :
    ∃ x : ℕ → ℝ, x 0 = -a ∧ x n = a ∧
      (∀ i ≤ n, -a ≤ x i ∧ x i ≤ a) ∧ ∀ i, dist (x i) (x (i+1)) < δ := by
  let d := 2*a/(n:ℝ)
  have hd : 0 < d := by unfold d; positivity
  have he : (n:ℝ)*d = 2*a := by unfold d; field_simp
  refine ⟨fun i => -a + (i:ℝ)*d, by simp, by dsimp only; rw [he]; ring, ?_, ?_⟩
  · intro i hi
    have hi' : (i:ℝ) ≤ n := by exact_mod_cast hi
    have hlo := mul_nonneg (Nat.cast_nonneg (α := ℝ) i) hd.le
    have hhi := mul_le_mul_of_nonneg_right hi' hd.le
    constructor <;> linarith
  · intro i
    simp only [Real.dist_eq, Nat.cast_add, Nat.cast_one]
    rw [show -a + (i:ℝ)*d - (-a + ((i:ℝ)+1)*d) = -d by ring, abs_neg, abs_of_pos hd]
    exact (div_lt_iff₀ hn).mpr hδ

/-- The strict-face form of the two dimensional Poincaré-Miranda theorem. -/
theorem miranda (ha : 0 < a) (hb : 0 < b) (F : Point → Point)
    (hc : ContinuousOn F (box a b))
    (left : ∀ p ∈ box a b, p.1 = -a → (F p).1 < 0)
    (right : ∀ p ∈ box a b, p.1 = a → 0 < (F p).1)
    (bottom : ∀ p ∈ box a b, p.2 = -b → (F p).2 < 0)
    (top : ∀ p ∈ box a b, p.2 = b → 0 < (F p).2) :
    ∃ p ∈ box a b, F p = (0,0) := by
  by_contra! h
  obtain ⟨p,hp,hmin⟩ := (box_compact a b).exists_isMinOn (box_nonempty ha hb)
    ((continuous_id.dist (continuous_const (y := ((0,0) : Point)))).comp_continuousOn hc)
  let e := dist (F p) ((0,0) : Point)
  have he : 0 < e := dist_pos.mpr (h p hp)
  obtain ⟨δ,hδ,hclose⟩ := Metric.uniformContinuousOn_iff.mp
    ((box_compact a b).uniformContinuousOn_of_continuous hc) e he
  obtain ⟨n,hn⟩ := exists_nat_gt ((2*a+2*b)/δ)
  have hn' : 0 < (n:ℝ) := lt_trans (by positivity) hn
  have hmesh := (div_lt_iff₀ hδ).mp hn
  obtain ⟨x,hx₀,hxₙ,hx,hxδ⟩ := mesh (δ := δ) ha hn' (by linarith)
  obtain ⟨y,hy₀,hyₙ,hy,hyδ⟩ := mesh (δ := δ) hb hn' (by linarith)
  let q := fun i j => (x i, y j)
  have hq (i j : ℕ) (hi : i ≤ n) (hj : j ≤ n) : q i j ∈ box a b :=
    ⟨⟨(hx i hi).1,(hy j hj).1⟩,(hx i hi).2,(hy j hj).2⟩
  let u := fun i j => color (F (q i j)).1
  let v := fun i j => color (F (q i j)).2
  have hL (j : ℕ) (hj : j ≤ n) : u 0 j = 1 :=
    ite_eq_left (left _ (hq 0 j (Nat.zero_le _) hj) hx₀).le
  have hR (j : ℕ) (hj : j ≤ n) : u n j = 0 :=
    ite_eq_right (right _ (hq n j le_rfl hj) hxₙ).not_ge
  have hB (i : ℕ) (hi : i ≤ n) : v i 0 = 1 :=
    ite_eq_left (bottom _ (hq i 0 hi (Nat.zero_le _)) hy₀).le
  have hT (i : ℕ) (hi : i ≤ n) : v i n = 0 :=
    ite_eq_right (top _ (hq i n hi le_rfl) hyₙ).not_ge
  obtain ⟨i,hi,j,hj,hu,hv⟩ := Grid.mixed n u v hL hR hB hT
  have hx' := hclose _ (hq i j hi.le hj.le) _ (hq (i+1) j hi hj.le)
    (by simp [Prod.dist_eq,q,hxδ i])
  have hy' := hclose _ (hq i j hi.le hj.le) _ (hq i (j+1) hi.le hj)
    (by simp [Prod.dist_eq,q,hyδ j])
  have hxy := hclose _ (hq i j hi.le hj.le) _ (hq (i+1) (j+1) hi hj)
    (by simp [Prod.dist_eq,q,max_lt_iff,hxδ i,hyδ j])
  simp only [Prod.dist_eq,max_lt_iff] at hx' hy' hxy
  have hm : e ≤ dist (F (q i j)) ((0,0) : Point) := hmin (hq i j hi.le hj.le)
  simp only [Prod.dist_eq,Real.dist_eq,sub_zero,le_max_iff] at hm
  rcases hm with h₁ | h₂
  · exact hu ⟨color_eq h₁ hx'.1, color_eq h₁ hy'.1, color_eq h₁ hxy.1⟩
  · exact hv ⟨color_eq h₂ hx'.2, color_eq h₂ hy'.2, color_eq h₂ hxy.2⟩

#print axioms miranda
end Closing.Tuning

