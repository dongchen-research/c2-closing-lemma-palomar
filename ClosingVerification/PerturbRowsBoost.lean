module

public import ClosingVerification.PerturbRowsNext

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [des : Closing.Design] [fig : Closing.OvalData]

/-! The rough readings imply improved bounds with constants independent of
the old curvature constant. In the first use of the oval argument, put
the difference between the weighted and unweighted intercepts entirely
in the last displacement. This does not affect the three offsets. -/
noncomputable section
open Filter Set Topology
namespace Closing.Fold.Perturb
open LinkRound Nominal Nominal.RoundBox DigitsReal Nominal.Rows CarryImprovement
set_option maxHeartbeats 1600000

variable {s A ρ τ Δ : ℝ} {d g : V} {b l : Three}

def adjust (d g : V) (b : Three) : V :=
  ![d 0,d 1,d 2,intercept d b (weights g) - ∑ i : Fin 3, (d i.castSucc + b i)]

theorem adjust_offset :
    offset (adjust d g b) b l = offset d b l := rfl

theorem adjust_intercept :
    intercept (adjust d g b) b 1 = intercept d b (weights g) := by
  norm_num [intercept,adjust,Fin.sum_univ_three]

def shiftBound (A : ℝ) := 300*roundConstant A

def slopeBound (A ρ : ℝ) :=
  2*A + 6*(A+A*ρ)*(coordConstant A + 8*roundConstant A)^4

/-- An intermediate scale for the displacement improvement. -/
theorem recover (h : Rounds (roundConstant A) s (adjust d g b) b l)
    (hw : ∀ i, |weights g i - 1| ≤ 1) (j : Fin 4) :
    |d j| ≤ 280*roundConstant A*s := by
  have hC := h.one
  have hs := h.pos
  have hpos : 0 ≤ roundConstant A*s := by positivity
  have hd := (improve_core h).2.1
  have h0 : |d 0| ≤ 64*roundConstant A*s := hd 0
  have h1 : |d 1| ≤ 64*roundConstant A*s := hd 1
  have h2 : |d 2| ≤ 64*roundConstant A*s := hd 2
  have hx (i : Fin 3) : |d i.castSucc| ≤ 64*roundConstant A*s := by
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
  have he (i : Fin 3) : |(weights g i - 1)*(d i.castSucc + b i)| ≤ 65*roundConstant A*s := by
    rw [abs_mul]
    apply (mul_le_of_le_one_left (abs_nonneg _) (hw i)).trans
    linarith only [abs_add_le (d i.castSucc) (b i),h.hb i,hx i]
  have h3 := abs_le.mp (hd 3)
  have h3' : |d 3| ≤ 280*roundConstant A*s := by
    have he0 := abs_le.mp (he 0)
    have he1 := abs_le.mp (he 1)
    have he2 := abs_le.mp (he 2)
    norm_num [adjust,intercept,Fin.sum_univ_three] at h3 he0 he1 he2
    rw [abs_le]
    constructor <;> linarith only [h3,he0,he1,he2,hpos]
  fin_cases j
  · exact h0.trans (by linarith)
  · exact h1.trans (by linarith)
  · exact h2.trans (by linarith)
  · exact h3'

theorem improved_derivative (h : Observed A ρ s d b l) (ha : 1 ≤ A) (hs : 0 < s) (hs' : s ≤ 1)
    (hR : Rounds (roundConstant A) s d b l) (hρ : 0 < ρ)
    (h₁ : 5*A^2*s^2 ≤ ρ^4) (h₂ : 5*A*s^2 ≤ ρ) :
    |h.a| ≤ slopeBound A ρ*s^4 := by
  have hpos : 0 < A := by linarith
  let k := coordConstant A + 8*roundConstant A
  have hc := constants ha
  have hk : 0 < k := by unfold k; linarith
  have hy (i : Fin 3) (e : Fin 4) : |h.Y i e| ≤ (A+A*ρ)*k^4*s^4 := by
    obtain ⟨hp,hq⟩ := initial_offsets h ha hs hs' i e
    have hd := (improve_core hR).1 i
    have he : |h.E i e| ≤ ρ := le_of_pow_le_pow_left₀ (by decide : (4:ℕ) ≠ 0)
      hρ.le (hp.trans h₁)
    have he' : |h.E i e| ≤ k*s := by
      have ht := mul_le_mul_of_nonneg_left (show s^2 ≤ s by nlinarith)
        (show 0 ≤ coordConstant A by linarith)
      unfold k
      rw [abs_le]
      constructor <;> linarith only [abs_le.mp hq,abs_le.mp hd,ht]
    have hu : |h.Y i e| ≤ ρ := le_trans
      (Finset.single_le_sum (f := fun j => |h.Y j e|) (fun j _ => abs_nonneg _)
        (Finset.mem_univ i)) ((initial_heights h ha hs hs' e).trans h₂)
    have ht := h.taylor i e he hu
    have hm : |(h.G i*kappa e)*(h.E i e)^4| ≤ A*|h.E i e|^4 := by
      rw [abs_mul,abs_pow]
      exact mul_le_mul_of_nonneg_right (h.hk i e) (by positivity)
    have hq₁ := mul_le_mul_of_nonneg_left he (show 0 ≤ A*|h.E i e|^4 by positivity)
    have hq₂ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) he' 4)
      (show 0 ≤ A+A*ρ by positivity)
    rw [abs_le]
    constructor <;> linarith only [abs_le.mp ht,abs_le.mp hm,hq₁,hq₂]
  have h0 := abs_le.mp (h.equation 0)
  have h3 := abs_le.mp (h.equation 3)
  norm_num [digit,Fin.sum_univ_three] at h0 h3
  change |h.a| ≤ (2*A+6*(A+A*ρ)*k^4)*s^4
  rw [abs_le]
  constructor <;> linarith only [h0,h3,abs_le.mp (hy 0 0),abs_le.mp (hy 1 0),
    abs_le.mp (hy 2 0),abs_le.mp (hy 0 3),abs_le.mp (hy 1 3),abs_le.mp (hy 2 3)]

variable {x : StripStep.Entry} {P : ℝ}

/-- The observed equations can have a smaller coefficient than the
one needed in the sharp cubic product estimate. -/
structure Rough (τ A s : ℝ) (x : StripStep.Entry) (d g : V) where
  p : Three
  pw : ∀ i, 1/4 ≤ p i ∧ p i ≤ 2
  obs : ∀ e, StripStep.Reading τ (A*s^4/32) (A*s^2/32) d g
    (Window.inc s x) (Window.shift s x) p e

def Rough.measured (r : Rough τ A s x d g) (hA : 2 ≤ A) (hs : 0 < s) (hs' : s ≤ 1)
    (ht : A*s^2 ≤ 1/2) (hx : Window.mass x ≤ 1)
    (hw : ∀ i, |weights g i - 1| ≤ 1/2) (hd : |slope g| ≤ A*s^2) :
    Measured τ A s (adjust d g (Window.inc s x)) (Window.inc s x) (Window.shift s x) := by
  have hpos : 0 < A := by linarith
  have hp (i : Fin 3) : 1/2 ≤ |weights g i| ∧ |weights g i| ≤ 2 := by
    have hh := abs_le.mp (hw i)
    rw [abs_of_nonneg (by linarith : 0 ≤ weights g i)]
    constructor <;> linarith
  refine ⟨1,r.p,slope g,fun i e => (r.obs e).y i,fun i e => (r.obs e).mem i,
    fun i => (StripStep.size_inc hs hA hx i).1,fun i => (StripStep.size_inc hs hA hx i).2,
    fun _ => by simp;positivity,r.pw,hd,?_,?_⟩
  · intro e
    rw [adjust_intercept]
    exact ((r.obs e).equation (by positivity) (fun i => (hp i).2)
      (hd.trans (by linarith))).trans (by linarith [show 0 ≤ A*s^4 by positivity])
  · intro i e
    rw [adjust_offset]
    have he := (r.obs e).coordinate_bound (by positivity) (by positivity)
      (fun j => (hp j).1) i
    exact he.trans (by
      have hn : 0 ≤ ∑ j, |r.p j * ((r.obs e).y j).2| :=
        Finset.sum_nonneg (fun _ _ => abs_nonneg _)
      have hh := mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one hs.le hs' (by decide : (2:ℕ) ≤ 4)) hpos.le
      linarith only [hh,mul_le_mul_of_nonneg_right hA hn,show 0 ≤ A*s^2 by positivity])

def Rough.readings (r : Rough τ A s x d g) (ha : A ≤ P)
    (hp : ∀ i, |weights g i - 1| ≤ P*s^3) (hd : |slope g| ≤ A*s^2) :
    StripStep.Readings τ P s x d := by
  have ht := mul_le_mul_of_nonneg_right ha (sq_nonneg s)
  have hu : A*s^4/32 ≤ P*s^4/32 :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ha (by positivity)) (by norm_num)
  have hv : A*s^2/32 ≤ P*s^2/32 := div_le_div_of_nonneg_right ht (by norm_num)
  refine ⟨g,r.p,r.pw,hp,hd.trans ht,fun e => ?_⟩
  let u := r.obs e
  exact ⟨u.y,u.mem,u.w,u.t,u.linkErr,u.h,u.start.trans hu,u.finish.trans hu,u.links,
    fun j => (u.linear j).trans hu,fun j => (u.drift j).trans hv,u.next,
    fun i => (u.height i).trans hu,fun i => (u.input i).trans hu⟩

/-- A radius and a displacement constant, both chosen before the
curvature bound for the old links. -/
structure Gain (τ A ρ s : ℝ) : Prop where
  large : 16 ≤ A
  pos : 0 < s
  one : s ≤ 1
  small : A*s^2 ≤ 1/2
  improve : ∀ (x : StripStep.Entry) (d g : V), Rough τ A s x d g → Window.mass x ≤ 1 →
    (∀ i, |weights g i - 1| ≤ 1/2) → |slope g| ≤ A*s^2 →
    (∀ j, |d j| ≤ 280*roundConstant A*s) ∧ |slope g| ≤ slopeBound A ρ*s^4 ∧
      ‖StripStep.normalized s x d‖ ≤ 1200*roundConstant A


theorem norm_of_small (hA : 2 ≤ A) (hs : 0 < s) (hx : Window.mass x ≤ 1)
    (hd : ∀ j, |d j| ≤ 280*roundConstant A*s) :
    ‖StripStep.normalized s x d‖ ≤ 1200*roundConstant A := by
  have hc := (constants (show 1 ≤ A by linarith)).2
  have hp : 0 < roundConstant A := by linarith
  have hu (j) := abs_le.mp (hd j)
  have hb (i) := abs_le.mp (StripStep.size_inc hs hA hx i).1
  have hl (i) := abs_le.mp (StripStep.size_inc hs hA hx i).2
  refine (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ 1200*roundConstant A)).mpr ?_
  intro j
  rw [Real.norm_eq_abs]
  fin_cases j <;> norm_num [StripStep.normalized,extend,offset,total,Fin.sum_univ_four,
    Fin.sum_univ_three] <;> rw [abs_div,abs_of_pos hs,div_le_iff₀ hs,abs_le] <;>
    constructor <;> linarith only [hu 0,hu 1,hu 2,hu 3,hb 0,hb 1,hb 2,hl 0,hl 1,hl 2,
      mul_le_mul_of_nonneg_right hc hs.le,mul_pos hp hs]

theorem gains (q : Switch.Data Δ) :
    ∀ᶠ A : ℝ in atTop, ∃ ρ > 0, ∀ᶠ s : ℝ in 𝓝[>] 0, Gain q.τ A ρ s := by
  filter_upwards [oval_constants q.τpos q.geom.ovals] with A h
  obtain ⟨ρ,hB⟩ := h
  refine ⟨ρ,hB.pos,?_⟩
  have ha := hB.large
  have hA : 2 ≤ A := by linarith
  have hs : ∀ᶠ s : ℝ in 𝓝 0,
      s < 1 ∧ A*s^2 < 1/2 ∧ 5*A^2*s^2 < ρ^4 ∧ 5*A*s^2 < ρ := by
    have he (f : ℝ → ℝ) (hf : Continuous f) (c : ℝ) (hc : f 0 < c) :
        ∀ᶠ s in 𝓝 (0:ℝ), f s < c := (hf.tendsto 0).eventually (gt_mem_nhds hc)
    have hr := hB.pos
    exact (gt_mem_nhds (by norm_num : (0:ℝ) < 1) : ∀ᶠ s in 𝓝 (0:ℝ), s < 1).and
      ((he (fun s => A*s^2) (by fun_prop) _ (by norm_num)).and
      ((he (fun s => 5*A^2*s^2) (by fun_prop) _ (by simp; positivity)).and
       (he (fun s => 5*A*s^2) (by fun_prop) _ (by simpa))))
  have h₁ : 1 ≤ A := by linarith
  filter_upwards [uniform_rounds h₁ hB.pos,hs.filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with s hu hsmall hpos
  have hsp : 0 < s := hpos
  obtain ⟨h',ht,hρ,hsρ⟩ := hsmall
  refine ⟨ha,hsp,h'.le,ht.le,?_⟩
  intro x d g r hx hw hd
  let m := r.measured hA hsp h'.le ht.le hx hw hd
  let o := from_ovals q.geom.ovals hB m
  have hR := hu _ _ _ o
  have he := recover hR (fun i => (hw i).trans (by norm_num))
  exact ⟨he,improved_derivative o h₁ hsp h'.le hR hB.pos hρ.le hsρ.le,
    norm_of_small hA hsp hx he⟩

#print axioms gains
#print axioms Rough.readings
end Closing.Fold.Perturb
