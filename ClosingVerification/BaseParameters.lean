module

public import ClosingVerification.BaseClock
public import ClosingVerification.FiberScale
public import ClosingVerification.LocalAssembly

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [des : Closing.Design] [fig : Closing.OvalData]
/-! Uniform parameter choices for the trapping and the strict chart tests.
The compact box for the quadratic switch precedes the tolerance, and
the final rates can be arbitrarily small. -/
noncomputable section
open scoped ContDiff Manifold
open Filter Topology Set
namespace Closing.Fold
open Local Global
variable {Δ b s σ l R M δ : ℝ} {K : Set Concrete.V} {d : Switch.Data Δ}

structure Scale (b R s : ℝ) (K : Set Concrete.V) : Prop where
  pos : 0 < s
  regime : s^4 < b^2
  exp : 2*s^4 ≤ b
  inverse : 128*R*s^4 < b
  shift : s^4 < 1/64
  tune : 1000*s^10 < 1/2
  switch : Escape.SwitchBox box R (s^4) K

theorem small_scales (hb : 0 < b) (R : ℝ) : ∃ K : Set Concrete.V, IsCompact K ∧
    ∀ᶠ s : ℝ in 𝓝[>] 0, Scale b R s K := by
  obtain ⟨L,hL,hx⟩ := Escape.switch_box box R
  have ht : Tendsto (fun s : ℝ => s^4) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi (0:ℝ))
      ((show Continuous (fun s : ℝ => s^4) by fun_prop).tendsto 0))
  have ha : ∀ᶠ s : ℝ in 𝓝 0, s^4 < b^2 ∧ 2*s^4 < b ∧
      128*R*s^4 < b ∧ s^4 < 1/64 ∧ 1000*s^10 < 1/2 := by
    apply IsOpen.mem_nhds (s := {s : ℝ | s^4 < b^2 ∧ 2*s^4 < b ∧
      128*R*s^4 < b ∧ s^4 < 1/64 ∧ 1000*s^10 < 1/2})
    · simp only [ofPred_and]
      repeat' first | apply IsOpen.inter | apply isOpen_lt
      all_goals fun_prop
    · norm_num [hb,sq_pos_of_pos hb]
  refine ⟨L,hL,?_⟩
  filter_upwards [self_mem_nhdsWithin,ha.filter_mono nhdsWithin_le_nhds,ht.eventually hx]
    with s hs h hx'
  exact ⟨hs,h.1,h.2.1.le,h.2.2.1,h.2.2.2.1,h.2.2.2.2,
    hx' ⟨by positivity,by linarith [h.2.2.2.1]⟩⟩

structure Slow (d : Switch.Data Δ) (M R δ σ l : ℝ) : Prop where
  pos : 0 < l
  lt : l < σ
  small : σ < 1/200
  clock : σ*M < δ
  residual : ‖d.e.toContinuousLinearMap‖ * (l*R) < δ/4

theorem small_rates (d : Switch.Data Δ) (M R : ℝ) (hδ : 0 < δ) :
    ∀ᶠ σ : ℝ in 𝓝[>] 0, ∀ l ∈ Ioo 0 σ, Slow d M R δ σ l := by
  have ha : ∀ᶠ p : ℝ × ℝ in 𝓝 (0,0), p.1 < 1/200 ∧ p.1*M < δ ∧
      ‖d.e.toContinuousLinearMap‖ * (p.2*R) < δ/4 := by
    apply IsOpen.mem_nhds (s := {p : ℝ × ℝ | p.1 < 1/200 ∧ p.1*M < δ ∧
      ‖d.e.toContinuousLinearMap‖ * (p.2*R) < δ/4})
    · simp only [ofPred_and]
      repeat' first | apply IsOpen.inter | apply isOpen_lt
      all_goals fun_prop
    · norm_num [hδ,show 0 < δ / 4 by positivity]
  obtain ⟨ε,hε,h⟩ := Metric.eventually_nhds_iff.mp ha
  filter_upwards [self_mem_nhdsWithin, (gt_mem_nhds hε : ∀ᶠ x in 𝓝 (0:ℝ), x < ε).filter_mono
    nhdsWithin_le_nhds] with σ hσ he
  intro l hl
  have hd : dist (σ,l) (0,0) < ε := by
    rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq,sub_zero,sub_zero,abs_of_pos hσ,abs_of_pos hl.1]
    exact max_lt he (hl.2.trans he)
  exact ⟨hl.1,hl.2,(h hd).1,(h hd).2.1,(h hd).2.2⟩

abbrev Rect (s : ℝ) := ↥(Tuning.parameterBox (s^10))

def rates (hb : 0 < b) (hs : 0 < s) (hσ : 0 < σ) (hl : 0 < l) : Rates :=
  ⟨b/s^4,b,σ,l,by positivity,hb,hσ,hl⟩

theorem rectangle (a : Scale b R s K) (p : Rect s) :
    0 < 1+p.val.2 ∧ p.val.2 ≤ 1 ∧ s^4*(1-p.val.1) < 1/32 := by
  have hp := Tuning.mem_box.mp p.property
  have h := a.tune
  have hu : 1-p.val.1 < 2 := by linarith
  have hs := a.pos
  refine ⟨by linarith,by linarith,?_⟩
  linarith [a.shift,mul_lt_mul_of_pos_left hu (by positivity : 0 < s^4)]

def model (d : Switch.Data Δ) (r : Rates) (a : Scale b R s K) (p : Rect s) : Formulas :=
  ⟨r,d.B,s^4,p.val.1,p.val.2,(rectangle a p).1⟩

theorem choose_rates (hb : 0 < b) (hb' : b < 1/100) (a : Scale b R s K)
    (hδ : 0 < δ) (t : Slow d M R δ σ l) :
    ∃ r : Rates, r.a = b/s^4 ∧ r.b = b ∧ r.σ = σ ∧ r.lam = l ∧
      Small r ∧ Escape.Fast r ∧ ∀ p, Escape.Tests (model d r a p) d.e M R δ := by
  let r := rates hb a.pos (t.pos.trans t.lt) t.pos
  have hs := a.pos
  have ha : 2 ≤ b/s^4 := (le_div_iff₀ (by positivity)).mpr a.exp
  have hi : R/(b/s^4) < 1/128 := by
    rw [div_div_eq_mul_div,div_lt_iff₀ hb]
    linarith [a.inverse]
  refine ⟨r,rfl,rfl,rfl,rfl,⟨hb',t.small⟩,⟨ha,show l ≤ 1/2 by linarith [t.lt,t.small]⟩,?_⟩
  intro p
  exact ⟨hδ,show b ≤ 1/10 by linarith,t.clock,t.residual,hi,(rectangle a p).2.2,(rectangle a p).2.1⟩
#print axioms choose_rates
end Closing.Fold
