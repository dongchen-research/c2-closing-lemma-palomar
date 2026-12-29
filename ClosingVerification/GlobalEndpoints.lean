module

public import ClosingVerification.GlobalTrapping

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [des : Closing.Design] [fig : Closing.OvalData]
/-! Solved saddle passages need bounds only on the incoming stable
coordinates and the outgoing unstable coordinates. -/
noncomputable section
open Set
namespace Closing.Fold
open Local Angular

def lengthBound (q : Bool) : Set ℝ := if q then Icc (-10) 2 else Icc (-1) 2
def widthBound (q : Bool) : ℝ := if q then 2 else 32

structure Entry (R : ℝ) (q : Bool) (x : Model) : Prop where
  y : x.1.1 ∈ lengthBound q
  stable : ‖x.2‖ ≤ R
  weak : q = true → |x.1.2.2.1| ≤ R

structure Exit (R : ℝ) (q : Bool) (x : Model) : Prop where
  clock : ∀ i, |x.1.2.1 i| ≤ widthBound q
  fast : ‖x.1.2.2.2‖ ≤ R
  weak : q = false → |x.1.2.2.1| ≤ R

def Stay (R : ℝ) (q : Bool) (x : Model) := Entry R q x ∧ Exit R q x
def loop (r : Rates) (q : Bool) : Model → Model := if q then r.Q else r.P
def leg (q : Bool) : Fin 4 := if q then 3 else 1

variable {r : Rates} {q : Bool} {x y : Model} {R : ℝ}

theorem Stay.bounded (h : Stay R q x) : Escape.Bounded box R q x := by
  obtain ⟨a,b⟩ := h
  refine ⟨?_,?_⟩
  · have ha := a.y
    have hb := b.clock 0
    have hc := b.clock 1
    cases q
    · change 2-x.1.1 ∈ Icc (0:ℝ) 3 ∧ |(32:ℝ)⁻¹ * (-x.1.2.1 0)| ≤ 1 ∧
        |(32:ℝ)⁻¹ * x.1.2.1 1| ≤ 1
      norm_num [lengthBound,widthBound,abs_mul,abs_inv,abs_neg] at ha hb hc ⊢
      exact ⟨⟨by linarith,by linarith⟩,by linarith,by linarith⟩
    · change x.1.1+14 ∈ Icc (4:ℝ) 16 ∧ |(2:ℝ)⁻¹ * x.1.2.1 0| ≤ 1 ∧
        |(2:ℝ)⁻¹ * x.1.2.1 1| ≤ 1
      norm_num [lengthBound,widthBound,abs_mul,abs_inv] at ha hb hc ⊢
      exact ⟨⟨by linarith,by linarith⟩,by linarith,by linarith⟩
  · simp only [Prod.norm_def,Real.norm_eq_abs,max_le_iff]
    exact ⟨⟨by cases q; exact b.weak rfl; exact a.weak rfl,b.fast⟩,a.stable⟩

theorem row_core (s : Formulas) (i : Fin 4) (hx : Entry R (source i) x)
    (hy : Stay R (target i) (s.step i x)) :
    basePos (target i) (s.step i x) ∈ core s.rates i := by
  refine ⟨?_,hy.bounded.1.2⟩
  have hl := hx.y
  have hσ := s.rates.hσ
  have hb := s.rates.hb
  fin_cases i <;> norm_num [source,lengthBound] at hl
  · change 2-(1+s.rates.σ*x.1.1) ∈ Icc (1-2*s.rates.σ) (1+10*s.rates.σ)
    constructor <;> nlinarith
  · change 2-(-s.rates.b*x.1.1) ∈ Icc (2-s.rates.b) (2+2*s.rates.b)
    constructor <;> nlinarith
  · change -6-x.1.1+14 ∈ Icc (6:ℝ) 9
    constructor <;> linarith
  · change s.rates.σ*x.1.1+14 ∈ Icc (14-10*s.rates.σ) (14+2*s.rates.σ)
    constructor <;> nlinarith

theorem Entry.next (h : Entry R q x) (hs : Small r) (hf : Escape.Fast r) :
    Entry R q (loop r q x) := by
  have ha := h.y
  have hl : ‖r.lam • Local.flip x.2‖ ≤ R := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos r.hl,Escape.flip_norm]
    exact (mul_le_of_le_one_left (norm_nonneg _) (by linarith [hf.lam])).trans h.stable
  cases q
  · refine ⟨?_,hl,by simp⟩
    change -r.b*x.1.1 ∈ Icc (-1:ℝ) 2
    change x.1.1 ∈ Icc (-1:ℝ) 2 at ha
    constructor <;> nlinarith [r.hb,hs.b,ha.1,ha.2]
  · refine ⟨?_,hl,?_⟩
    · change r.σ*x.1.1 ∈ Icc (-10:ℝ) 2
      change x.1.1 ∈ Icc (-10:ℝ) 2 at ha
      constructor <;> nlinarith [r.hσ,hs.σ,ha.1,ha.2]
    · intro _
      change |-x.1.2.2.1/r.a| ≤ R
      rw [abs_div,abs_neg,abs_of_pos r.ha]
      exact (div_le_self (abs_nonneg _) (by linarith [hf.a])).trans (h.weak rfl)

theorem Exit.prev (h : Exit R q (loop r q x)) (hs : Small r) (hf : Escape.Fast r) :
    Exit R q x := by
  have hw : ‖r.lam⁻¹ • x.1.2.2.2‖ ≤ R := by cases q <;> exact h.fast
  have h0 : ‖x.1.2.2.2‖ ≤ R := by
    rw [← smul_inv_smul₀ r.hl.ne' x.1.2.2.2,norm_smul,Real.norm_eq_abs,abs_of_pos r.hl]
    exact (mul_le_of_le_one_left (norm_nonneg _) (by linarith [hf.lam])).trans hw
  have hc := h.clock
  cases q
  · refine ⟨?_,h0,?_⟩
    · change ∀ i, |r.σ⁻¹ * Local.flip x.1.2.1 i| ≤ 32 at hc
      simp only [abs_mul,abs_inv,abs_of_pos r.hσ,inv_mul_le_iff₀ r.hσ] at hc
      intro i
      have h₁ := hc 0
      have h₂ := hc 1
      change |-(x.1.2.1 0)| ≤ _ at h₁
      rw [abs_neg] at h₁
      change |x.1.2.1 1| ≤ _ at h₂
      change |x.1.2.1 i| ≤ 32
      fin_cases i <;> norm_num <;> linarith [hs.σ]
    · intro _
      have hh : |-r.a*x.1.2.2.1| ≤ R := h.weak rfl
      rw [abs_mul,abs_neg,abs_of_pos r.ha] at hh
      exact (le_mul_of_one_le_left (abs_nonneg _) (by linarith [hf.a])).trans hh
  · refine ⟨?_,h0,by simp⟩
    change ∀ i, |r.b⁻¹ * rot x.1.2.1 i| ≤ 2 at hc
    simp only [abs_mul,abs_inv,abs_of_pos r.hb,inv_mul_le_iff₀ r.hb] at hc
    have h₁ := abs_le.mp (hc 0)
    have h₂ := abs_le.mp (hc 1)
    intro i
    change |x.1.2.1 i| ≤ 2
    rw [← rot_left x.1.2.1]
    fin_cases i <;> norm_num [rotInv] <;> apply abs_le.mpr <;> constructor <;> linarith [hs.b]

end Closing.Fold
