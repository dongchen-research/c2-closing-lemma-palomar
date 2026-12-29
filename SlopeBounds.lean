module

public import ShiftLift
public import Origin

@[expose] public section
/-! Uniform slope bound near the nominal projection. The row projection
entries never enter the inequality. -/
noncomputable section
namespace C2.Transfer.Nominal
open C2.Compatibility.Special Closing.Analytic.Polar
open Filter Topology

def centerR (x : Pars) : Digit → ℝ
  | .a => x .c₀
  | .b => x .c₁
  | .c => x .c₂
  | .d => -(x .c₀+x .c₁+x .c₂)

def coeffA (x : Pars) := x .tau/2*(1 - x .c₀*x .c₁*x .c₂*centerR x .d)
def coeffB (x : Pars) :=
  x .tau/2*(x .c₀*x .c₁*x .c₂+(x .c₀*x .c₁+x .c₀*x .c₂+x .c₁*x .c₂)*centerR x .d)
def coeffM (x : Pars) :=
  x .g - 1 + x .tau/2*(2 - (x .c₀*x .c₁+x .c₀*x .c₂+x .c₁*x .c₂+
    (x .c₀+x .c₁+x .c₂)*centerR x .d)) - coeffB x

theorem centerR_eq (x : Pars) (e : Digit) : (centerR x e : ℂ) = digit (lifts x) e := by
  cases e <;> simp [centerR,digit,lifts]

theorem coeffs (x : Pars) :
    (coeffA x : ℂ) = (gRow (lifts x)).α ∧
    (coeffB x : ℂ) = (gRow (lifts x)).β ∧
    (coeffM x : ℂ) = (gRow (lifts x)).m := by
  simp only [coeffM,coeffA,coeffB,Row.m,gRow,yrow,piD,a₀,a₁,a₂]
  push_cast
  simp only [centerR_eq,lifts]
  constructor
  · ring
  constructor <;> ring

def realSlope (x : Pars) (l : Label) (e : Digit) (u : ℝ) :=
  let C := centerR x e
  let a : ℝ := if l = .x then 1 else 0
  (1+x .del*a*u)*coeffM x - coeffA x - coeffB x*(C+C^2) - x .nu*u*(1+C^2+x .del*a*u)

theorem slope_eq (x : Pars) (l : Label) (e : Digit) (u : ℝ) :
    (realSlope x l e u : ℂ) = Moving.slope (lifts x) l e u := by
  have hx : (((if l = .x then 1 else 0 : ℝ)) : ℂ) = (Lab l).1 := by
    cases l <;> simp [Lab]
  unfold realSlope
  simp only [Complex.ofReal_add,Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_one,
    Complex.ofReal_pow,hx,centerR_eq,(coeffs x).1,(coeffs x).2.1,(coeffs x).2.2,
    Moving.slope,Row.n,contact,lifts]
  ring

structure SmallSlope (x : Pars) : Prop where
  digit : ∀ e, |centerR x e| < 1
  delta : |x .del| < 51/100
  nu : |x .nu| < 1/125
  A : |coeffA x| < 1/1000
  B : |coeffB x| < 1/1000
  M : 3/50 < coeffM x

theorem slope_pos (x : Pars) (h : SmallSlope x) (l : Label) (e : Digit) (u : ℝ) (hu : |u| ≤ 1) :
    0 < realSlope x l e u := by
  let C := centerR x e
  let a : ℝ := if l = .x then 1 else 0
  have ha : |a| ≤ 1 := by unfold a; split <;> norm_num
  have hd : |x .del*a*u| ≤ 51/100 := by
    rw [abs_mul,abs_mul]
    exact (mul_le_mul (mul_le_mul h.delta.le ha (abs_nonneg _) (by norm_num))
      hu (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have hl : 49/100 ≤ 1+x .del*a*u := by linarith [(abs_le.mp hd).1]
  have hm : 49/100*(3/50) ≤ (1+x .del*a*u)*coeffM x :=
    mul_le_mul hl h.M.le (by norm_num) (by linarith)
  have hC : |C| ≤ 1 := (h.digit e).le
  have hD : |C^2| ≤ 1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) hC
  have hCD : |C+C^2| ≤ 2 := (abs_add_le _ _).trans (by linarith)
  have hB : |coeffB x*(C+C^2)| ≤ 1/1000 * 2 := by
    rw [abs_mul]
    exact mul_le_mul h.B.le hCD (abs_nonneg _) (by norm_num)
  have ht : |1+C^2+x .del*a*u| ≤ 251/100 := by
    apply (abs_add_le _ _).trans
    linarith [abs_add_le (1:ℝ) (C^2),abs_one (α:=ℝ)]
  have hN : |x .nu*u*(1+C^2+x .del*a*u)| ≤ 1/125 * 1 * (251/100) := by
    rw [abs_mul,abs_mul]
    exact mul_le_mul (mul_le_mul h.nu.le hu (abs_nonneg _) (by norm_num)) ht
      (abs_nonneg _) (by norm_num)
  change 0 < (1+x .del*a*u)*coeffM x - coeffA x - coeffB x*(C+C^2) - x .nu*u*(1+C^2+x .del*a*u)
  linarith [(abs_lt.mp h.A).2,(abs_le.mp hB).2,(abs_le.mp hN).2]

theorem slopes_of_small (x : Pars) (h : SmallSlope x) : Moving.Slopes (lifts x) := by
  intro l e u hu
  rw [←slope_eq]
  exact Complex.ofReal_ne_zero.mpr (slope_pos x h l e u hu).ne'

theorem smallSlope_base (τ ρ c L : ℝ) (ht : 0 ≤ τ) (ht' : τ ≤ 1/1073741824)
    (hr : 0 ≤ ρ) (hr' : ρ ≤ 1/128) : SmallSlope (base τ ρ c L) := by
  constructor
  · intro e
    cases e <;> norm_num [base,centerR]
  · norm_num [base]
  · rw [abs_lt]; simp only [base]; constructor <;> linarith
  · rw [abs_lt]; norm_num [coeffA,centerR,base]; constructor <;> linarith
  · rw [abs_lt]; norm_num [coeffB,centerR,base]; constructor <;> linarith
  · norm_num [coeffM,coeffB,centerR,base]; linarith

theorem slopes_near (τ ρ c L : ℝ) (ht : 0 ≤ τ) (ht' : τ ≤ 1/1073741824)
    (hr : 0 ≤ ρ) (hr' : ρ ≤ 1/128) :
    ∀ᶠ x in 𝓝 (base τ ρ c L), Moving.Slopes (lifts x) := by
  let b := base τ ρ c L
  have h := smallSlope_base τ ρ c L ht ht' hr hr'
  have cr (e : Digit) : Continuous (fun x => centerR x e) := by
    cases e <;> simp only [centerR] <;> fun_prop
  have cA : Continuous coeffA := by unfold coeffA; fun_prop
  have cB : Continuous coeffB := by unfold coeffB; fun_prop
  have cM : Continuous coeffM := by unfold coeffM; fun_prop
  have cen : ∀ᶠ x in 𝓝 b, ∀ e, |centerR x e| < 1 := by
    rw [eventually_all]
    intro e
    exact ((cr e).abs.tendsto b).eventually_lt tendsto_const_nhds (h.digit e)
  filter_upwards [cen,((continuous_apply Param.del : Continuous (fun x : Pars => x .del)).abs.tendsto b).eventually_lt
    tendsto_const_nhds h.delta,
    ((continuous_apply Param.nu : Continuous (fun x : Pars => x .nu)).abs.tendsto b).eventually_lt
      tendsto_const_nhds h.nu,
    (cA.abs.tendsto b).eventually_lt tendsto_const_nhds h.A,
    (cB.abs.tendsto b).eventually_lt tendsto_const_nhds h.B,
    tendsto_const_nhds.eventually_lt (cM.tendsto b) h.M] with x e d n a f m
  exact slopes_of_small x ⟨e,d,n,a,f,m⟩

#print axioms slopes_near
end C2.Transfer.Nominal
