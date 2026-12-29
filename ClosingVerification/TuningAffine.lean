module

public import ClosingVerification.TuningSelection

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [des : Closing.Design]

/-! Explicit four-step estimates for the nominal scalar comparison.
Write U for the running scalar argument and V for its derivative.
After one old link and the following passage the model is
U ↦ U+αᵢ+γᵢU, V ↦ (1+γᵢ)V. We allow ϱ/100 errors in the scalar
and the local slope. The last link has no following passage. -/
noncomputable section
namespace Closing.Tuning
open DigitsReal

def α (r : ℝ) (D : Scalar) (i : Fin 4) := D (center r i) / (r * width i)
def γ (r : ℝ) (D : Scalar) (i : Fin 4) := deriv D (center r i)

structure Small (r ϱ : ℝ) : Prop where
  rpos : 0 < r
  rbound : r ≤ 1/10
  pos : 0 < ϱ
  bound : ϱ ≤ 1/10000000000
  ratio : 1101*ϱ ≤ r/1000000

variable {r ϱ x : ℝ} {D E : Scalar} {U V : ℕ → ℝ}

theorem coefficients (hs : Small r ϱ) (hb : jet D ∈ parameterBox ϱ) (ht : Tangent r ϱ D)
    (i : Fin 4) : |α r D i| ≤ 1/1000000 ∧ |γ r D i| ≤ 101*ϱ := by
  have hw : 1 ≤ width i := DigitsReal.width_ge i
  have hw' : 0 < width i := by linarith
  have h₀ : |D 0| ≤ 1000*ϱ := abs_le.mpr ⟨hb.1.1,hb.2.1⟩
  have h₁ : |deriv D 0| ≤ 100*ϱ := abs_le.mpr ⟨hb.1.2,hb.2.2⟩
  have hm : |deriv D 0 * center r i| ≤ 100*ϱ*1 := by
    rw [abs_mul]
    exact mul_le_mul h₁ (center_abs hs.rpos hs.rbound i) (abs_nonneg _) ((abs_nonneg _).trans h₁)
  obtain ⟨hc,hd⟩ := ht _ (center_mem r i)
  rw [abs_le] at hc hd hm h₀ h₁
  constructor
  · rw [α,abs_div,abs_of_pos (mul_pos hs.rpos hw'),div_le_iff₀ (mul_pos hs.rpos hw'),abs_le]
    constructor <;> linarith [hs.ratio,mul_le_mul_of_nonneg_left hw hs.rpos.le]
  · rw [γ,abs_le]
    constructor <;> linarith

/-- Bounds on the nominal chain at x and on the final solve error. -/
structure ChainAt (r ϱ : ℝ) (D E : Scalar) (x : ℝ) (U V : ℕ → ℝ) : Prop where
  start : U 0 = x
  slope : V 0 = 1
  values : ∀ i : Fin 4,
    |U (i.val+1) - U i.val - α r D i - γ r D i * U i.val| ≤ ϱ/100
  slopes : ∀ i : Fin 4,
    |V (i.val+1) - (1 + γ r D i) * V i.val| ≤ ϱ/100 * |V i.val|
  output : |E x - (U 4 - x)| ≤ ϱ/8
  derivative : |deriv E x - (V 4 - 1)| ≤ ϱ/8

private theorem drift (hs : Small r ϱ) (hb : jet D ∈ parameterBox ϱ)
    (ht : Tangent r ϱ D) (hx : x ∈ intervals r) (h : ChainAt r ϱ D E x U V)
    (n : ℕ) (hn : n ≤ 4) :
    |U n - x| ≤ (n:ℝ)/100000 ∧ |V n - 1| ≤ (n:ℝ)/100000 := by
  induction n with
  | zero => simp [h.start,h.slope]
  | succ n ih =>
    let i : Fin 4 := ⟨n,hn⟩
    obtain ⟨hu,hv⟩ := ih (by omega)
    have hn' : (n:ℝ) ≤ 4 := by exact_mod_cast (show n ≤ 4 by omega)
    have hU : |U n| ≤ 3 := by
      have hx' := intervals_abs hs.rpos hs.rbound hx
      rw [abs_le] at hu hx' ⊢
      constructor <;> linarith
    have hV : |V n| ≤ 2 := by
      rw [abs_le] at hv ⊢
      constructor <;> linarith
    obtain ⟨ha,hg⟩ := coefficients hs hb ht i
    have hl : 0 ≤ 101*ϱ := by linarith [hs.pos]
    have h₁ : |γ r D i * U n| ≤ 101*ϱ*3 := by
      rw [abs_mul]
      exact mul_le_mul hg hU (abs_nonneg _) hl
    have h₂ : |γ r D i * V n| ≤ 101*ϱ*2 := by
      rw [abs_mul]
      exact mul_le_mul hg hV (abs_nonneg _) hl
    have h₃ : |U (n+1) - U n - α r D i - γ r D i * U n| ≤ ϱ/100 := h.values i
    have h₄ : |V (n+1) - (1 + γ r D i) * V n| ≤ ϱ/100 * 2 :=
      (h.slopes i).trans (mul_le_mul_of_nonneg_left hV (by linarith [hs.pos]))
    simp only [abs_le,Nat.cast_add,Nat.cast_one] at h₁ h₂ h₃ h₄ hu hv ha ⊢
    constructor
    · constructor <;> linarith only [h₁,h₃,hu,ha,hs.bound]
    · constructor <;> linarith only [h₂,h₄,hv,hs.bound]

private theorem incremental (hs : Small r ϱ) (hb : jet D ∈ parameterBox ϱ)
    (ht : Tangent r ϱ D) (hx : x ∈ intervals r) (h : ChainAt r ϱ D E x U V) (i : Fin 4) :
    |U (i.val+1) - U i.val - α r D i - γ r D i * x| ≤ ϱ/32 ∧
    |V (i.val+1) - V i.val - γ r D i| ≤ ϱ/32 := by
  obtain ⟨hu,hv⟩ := drift hs hb ht hx h i.val i.isLt.le
  have hn : (i.val:ℝ) ≤ 4 := by exact_mod_cast i.isLt.le
  have hU : |U i.val - x| ≤ 1/10000 := by linarith
  have hV : |V i.val - 1| ≤ 1/10000 := by linarith
  have hV' : |V i.val| ≤ 2 := by
    rw [abs_le] at hV ⊢
    constructor <;> linarith
  have hg := (coefficients hs hb ht i).2
  have hl : 0 ≤ 101*ϱ := by linarith [hs.pos]
  have h₁ : |γ r D i * (U i.val - x)| ≤ 101*ϱ*(1/10000) := by
    rw [abs_mul]; exact mul_le_mul hg hU (abs_nonneg _) hl
  have h₂ : |γ r D i * (V i.val - 1)| ≤ 101*ϱ*(1/10000) := by
    rw [abs_mul]; exact mul_le_mul hg hV (abs_nonneg _) hl
  have h₃ := h.values i
  have h₄ := (h.slopes i).trans (mul_le_mul_of_nonneg_left hV' (by linarith [hs.pos]))
  simp only [abs_le] at h₁ h₂ h₃ h₄ ⊢
  constructor
  · constructor <;> linarith only [h₁,h₃,hs.pos]
  · constructor <;> linarith only [h₂,h₄,hs.pos]

theorem comparison_from_chain (hs : Small r ϱ) (hb : jet D ∈ parameterBox ϱ)
    (ht : Tangent r ϱ D) (h : ∀ x ∈ intervals r, ∃ U V, ChainAt r ϱ D E x U V) :
    Comparison r ϱ D E := by
  intro x hx
  obtain ⟨U,V,hc⟩ := h x hx
  have hh := incremental hs hb ht hx hc
  have h₀ := hh 0
  have h₁ := hh 1
  have h₂ := hh 2
  have h₃ := hh 3
  have h₄ := hc.output
  have h₅ := hc.derivative
  have ha : (affine r D).1 = ∑ i : Fin 4, α r D i := rfl
  have hg : (affine r D).2 = ∑ i : Fin 4, γ r D i := rfl
  rw [ha,hg]
  norm_num [Fin.sum_univ_succ,abs_le,hc.start,hc.slope] at h₀ h₁ h₂ h₃ h₄ h₅ ⊢
  constructor
  · constructor <;> linarith only [h₀.1,h₁.1,h₂.1,h₃.1,h₄]
  · constructor <;> linarith only [h₀.2,h₁.2,h₂.2,h₃.2,h₅]

/-- A single parameter pair meets all levels if the one-round scalar
comparisons and the other propagated bounds hold on admissible prefixes. -/
theorem select_chain (hs : Small r ϱ) (d : Sequence) (OK : ℕ → Point → Prop)
    (h0 : ∀ p ∈ parameterBox ϱ, (∀ x, d 0 p x = p.1 + p.2*x) ∧ OK 0 p)
    (hc : ∀ n, ContinuousOn (pairs d n) (admissible r ϱ d OK n))
    (step : ∀ n, ∀ p ∈ admissible r ϱ d OK (n+1),
      (∀ x ∈ intervals r, ∃ U V, ChainAt r ϱ (d n p) (d (n+1) p) x U V) ∧ OK (n+1) p) :
    ∃ p ∈ parameterBox ϱ, ∀ n, pairs d n p ∈ parameterBox ϱ ∧
      Tangent r ϱ (d n p) ∧ OK n p := by
  apply select hs.rpos hs.rbound hs.pos d OK h0 hc
  intro n p hp
  obtain ⟨hb,ht,_⟩ := hp.2 n (Nat.lt_succ_self n)
  obtain ⟨hc',ho⟩ := step n p hp
  exact ⟨comparison_from_chain hs hb ht hc',ho⟩

#print axioms comparison_from_chain
#print axioms select_chain
end Closing.Tuning

