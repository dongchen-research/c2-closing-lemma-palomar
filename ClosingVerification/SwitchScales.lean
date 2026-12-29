module

public import ClosingVerification.RoundExclusion
public import ClosingVerification.Switch

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [des : Closing.Design] [fig : Closing.OvalData]

/-! The switch parameters at every depth come from one perturbation.
Use s = r^(1/4) and index zero for the first visit. The origin jet
and shifts in Seed are unscaled. Angles are in turns. -/
noncomputable section
namespace Closing.Switch
open Window Filter Topology
local instance : Fact (0 < (1:ℝ)) := ⟨one_pos⟩
abbrev Seed := (ℝ × ℝ) × ℝ × Angular.Y × Lin × ℝ × ℝ
abbrev Tail := DigitsReal.V × ℝ × DigitsReal.V
abbrev Log := Tape Angular.Y Lin

def base (b θ : ℝ) : Seed := ((b,θ),1,0,0,0,0)

def atLevel (s : ℝ) (a : Seed) (i : ℕ) (t : Tail) : Record Angular.Y Lin :=
  let k := i+1
  let h := (-a.1.1)^k
  (((k • (a.1.2 : Ang)),
    (((s^9 * (a.1.1^2)^k)⁻¹ • a.2.2.1),
      ((s^9 * h)⁻¹ • a.2.2.2.1),(a.2.1^k-1)/s^9),
    a.2.2.2.2.1/(s^5*h),a.2.2.2.2.2/(s^5*h)),t)

def trace (s : ℝ) (a : Seed) (t : ℕ → Tail) : Log :=
  fun i => atLevel s a i (t i)

theorem step {s : ℝ} {a : Seed} (ha : 0 < a.1.1) (hs : 0 < s)
    (i : ℕ) (t u : Tail) :
    Advance s a.1.1 a.1.2 a.2.1 (atLevel s a i t) (atLevel s a (i+1) u) := by
  have hn : a.1.1 ≠ 0 := ha.ne'
  unfold Advance
  simp only [z,jet,U,W,atLevel,smul_smul]
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · rw [add_nsmul,one_nsmul]
  · rw [pow_succ (a.1.1^2) (i+1)]
    congr 1
    field_simp
  · rw [pow_succ (-a.1.1) (i+1)]
    congr 1
    field_simp
  · rw [pow_succ a.2.1 (i+1)]
    field_simp
    ring
  · rw [pow_succ (-a.1.1) (i+1)]
    field_simp
  · rw [pow_succ (-a.1.1) (i+1)]
    field_simp


def magnitude (s : ℝ) (i : ℕ) (a : Seed) : ℝ :=
  max ((|(s^9*(a.1.1^2)^(i+1))⁻¹| * ‖a.2.2.1‖ +
    |(s^9*(-a.1.1)^(i+1))⁻¹| * ‖a.2.2.2.1‖) + |(a.2.1^(i+1)-1)/s^9|)
    (|a.2.2.2.2.1/(s^5*(-a.1.1)^(i+1))| + |a.2.2.2.2.2/(s^5*(-a.1.1)^(i+1))|)

theorem mass_eq (s : ℝ) (a : Seed) (t : ℕ → Tail) (i : ℕ) :
    mass (trace s a t i) = magnitude s i a := by
  simp only [mass,jet,U,W,trace,atLevel,norm_smul,Real.norm_eq_abs,magnitude]

set_option maxHeartbeats 750000 in
theorem mass_cont {s b θ : ℝ} (hs : 0 < s) (hb : 0 < b) (i : ℕ) :
    ContinuousAt (magnitude s i) (base b θ) := by
  have hn : -b ≠ 0 := neg_ne_zero.mpr hb.ne'
  unfold magnitude
  fun_prop (disch := simp only [base]; first | positivity | exact mul_ne_zero (pow_ne_zero _ hs.ne') (pow_ne_zero _ hn))

private theorem upper {X : Type} [TopologicalSpace X] {f : X → ℝ} {x : X} {a : ℝ}
    (hc : ContinuousAt f x) (h : f x < a) : ∀ᶠ y in 𝓝 x, f y ≤ a :=
  (hc.eventually (gt_mem_nhds h)).mono fun _ hy => le_of_lt hy

set_option maxRecDepth 4096 in
theorem initial {s b θ : ℝ} (hs : 0 < s) (hb : 0 < b) (L : ℕ) :
    ∀ᶠ a : Seed in 𝓝 (base b θ), 0 < a.1.1 ∧ |a.2.1 - 1| ≤ s^120 ∧
    ∀ (t : ℕ → Tail) i, i < L+2 → mass (trace s a t i) ≤ 1 := by
  have h₁ : ∀ᶠ a : Seed in 𝓝 (base b θ), 0 < a.1.1 :=
    continuous_fst.fst.continuousAt.eventually (lt_mem_nhds hb)
  have h₂ : ∀ᶠ a : Seed in 𝓝 (base b θ), |a.2.1-1| ≤ s^120 := by
    have ht : Continuous (fun a : Seed => |a.2.1-1|) := by fun_prop
    have he : |(base b θ).2.1 - 1| < s^120 := by simp [base]; positivity
    exact upper (x := base b θ) ht.continuousAt he
  have h₃ : ∀ᶠ a : Seed in 𝓝 (base b θ),
      ∀ i : Fin (L+2), magnitude s i.val a ≤ 1 := by
    apply eventually_all.mpr
    intro i
    have he : magnitude s i.val (base b θ) < 1 := by simp [magnitude,base]
    exact upper (mass_cont (θ := θ) hs hb i.val) he
  filter_upwards [h₁,h₂,h₃] with a ha hq hi
  refine ⟨ha,hq,fun t i h => ?_⟩
  rw [mass_eq]; exact hi ⟨i,h⟩

#print axioms step
#print axioms initial
end Closing.Switch
