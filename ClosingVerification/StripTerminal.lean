module

public import ClosingVerification.ActualRetained

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [des : Closing.Design] [fig : Closing.OvalData]

/-! Physical terminal scalar estimates from clock data and step bounds.
The normalized mixed input is controlled before any weak scalar estimate. -/
noncomputable section
open Filter Set Topology Function Metric
open scoped NNReal ContDiff Manifold
namespace Closing.StripPeriodic
open Angular Local Local.Escape Local.Escape.FilterData Mixed Center Global StripDomain
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 100000


section Gates
open StripGate StripOrbit
variable {Δ b R s σ l δ t ε : ℝ} {K : Set Concrete.V} {d : Switch.Data Δ}
    {a : Fold.Family d b R s σ l δ K} {p : Fold.Rect s} {C : Frame (nominal a p)}
    (c : Solution a p C)


def RawSwitch (d : Switch.Data Δ) (t r β ε ρ : ℝ) (k : ℕ) (P Q : Model) : Prop :=
  |ρ^k-1| ≤ ε ∧ ∃ (x : Concrete.V) (u : Angular.U),
    ‖((-β)^k)⁻¹ • Center.observe r (axis u)‖ ≤ ε ∧
    P.1.1 = (-β)^k*x.1 ∧ zRead Q.1.2.1 = (-β)^k • x.2.1 ∧
    pair P Q = switchPair r (axis u + (-β)^k • Sample.inputs x) ∧
    ‖Global.equations d x‖ ≤ t*r*(1+‖x‖+‖x‖^2)

/-- The residual and the two actual scalar observations are obtained
before requiring any estimates on the passage clocks or weak scalars. -/
theorem periodic_raw (h : Tuned d b s t ε)
    (hP : Saddle.RegularAt (nominal a p) (fun g => ⇑(C.P g)))
    (β θ ratio : Global.Diff → ℝ) :
    ∀ᶠ g : Global.Diff in 𝓝 (nominal a p), b/2 ≤ β g → β g ≤ 1/16 → |ratio g-1| ≤ s^9 →
    ∀ (y : M), SwitchArrow a p g y →
    let P := C.P g (recover false y)
    let Q := C.Q g (recover true (g y))
    ∀ (i : ℕ) (v : Switch.Tail),
      c.good β θ ratio g i v →
      ‖Q.1.2.2.2‖ + 2*‖P.2‖ ≤ s^9*((-β g)^(i+1))^2 →
      ∀ (k : ℕ), i+1 ≤ k → k ≤ i+1+1 →
      RawSwitch d t (s^4) (β g) ε (ratio g) k P Q := by
  obtain ⟨e,w,r,_,hD,hw,hJ,he⟩ := switch_domain a p C hP c
  filter_upwards [he,h.residual w hD] with g hg hf
  intro hβ hβ' hratio y hy P Q i v hgood htail k hi hk
  obtain ⟨z,hz,hq,_,hK,hf'⟩ := hg.2 y hy
  change prep z = P at hz
  have hz' : Q = C.read g z := hq.symm
  have hb₀ : 0 < b := a.rate ▸ a.r.hb
  have hb₂ : 0 < b/2 := by positivity
  have hβ₀ := hb₂.trans_le hβ
  have hε : 0 ≤ ε := le_trans (pow_nonneg h.pos.le 5) h.observed
  have ht : 0 ≤ t*s^4 := (by positivity : 0 ≤ 5*ε).trans h.clock
  obtain ⟨hrad,hshift⟩ := extend_shifts c β θ ratio hβ₀ hratio h.size
    hgood hi hk h.radial h.observed (h.next.trans (mul_le_mul_of_nonneg_right hβ hε))
  have hnz (j : ℕ) : (-β g)^j ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr hβ₀.ne')
  obtain ⟨x,hx⟩ := scaled_input (hnz k) (c.recentered.shift g) (mixedInput C g (s^4) z)
  have hphys : (C.replace g z).1 =
      Local.physical (s^4) (axis (c.recentered.shift g) + (-β g)^k • Sample.inputs x) := by
    rw [← hx]
    exact (Local.physical_inverse (by linarith [a.scale.shift]) _).symm
  obtain ⟨h₁,h₂,h₃⟩ := mixed_components hz.symm hz' hphys
  refine ⟨hrad,x,c.recentered.shift g,hshift,h₁,h₂,h₃,?_⟩
  let j := k - (i+1)
  let α := (-β g)^j
  have hj : j ≤ 1 := by unfold j; omega
  have hα : b/2 ≤ |α| ∧ |α| ≤ 1 := by
    unfold α
    rw [abs_pow,abs_neg,abs_of_pos hβ₀]
    rcases (show j = 0 ∨ j = 1 by omega) with h₀|h₀
    · rw [h₀,pow_zero]; constructor <;> linarith
    · rw [h₀,pow_one]; exact ⟨hβ,by linarith⟩
  apply move_scale ht hb₂ hα.1 hα.2
  have hinput : w.input g ((-β g)^(i+1)) (α • x) = mixedInput C g (s^4) z := by
    rw [hx,Center.Result.input,hw]
    unfold α
    rw [← scaled_input_add, show i+1+j = k by unfold j; omega]
  refine hf _ _ (hnz (i+1)) (by rw [hinput]; exact hK) ?_

  have h₄ : ‖e.scalar g (mixedInput C g (s^4) z)‖ ≤ s^9*((-β g)^(i+1))^2 := by
    rw [hz'] at htail
    rw [← hz] at htail
    exact hf'.trans htail
  obtain ⟨hμ,hj⟩ := c.coefficients β θ ratio hgood
  let H := (-β g)^(i+1)
  have h₅ : ‖(H^2)⁻¹ • e.scalar g (mixedInput C g (s^4) z)‖ ≤ s^9 := by
    have hp : 0 < H^2 := sq_pos_of_ne_zero (hnz (i+1))
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp),inv_mul_le_iff₀ hp,mul_comm]
    exact h₄
  unfold Center.Result.Fits
  rw [hinput,hg.1,hJ]
  exact ⟨(add_le_add h₅ hμ).trans_eq (by ring),
    hj.trans (by linarith [pow_pos h.pos 9])⟩

#print axioms periodic_raw

end Gates


section Terminal
open StripOrbit StripGate
variable {Δ : ℝ}

/-- Bound both *physical* switch scalars by a constant times β^k.
The constant is chosen before both rates and the scalar scale. There
is no upper bound on the two lengths n,m and no assumption on the
scaled hidden coordinates or terminal scalars. -/
theorem terminal_bound (d : Switch.Data Δ) :
    ∃ δ D : ℝ, 0 < δ ∧ 1 ≤ D ∧
    ∀ {t r ε β γ : ℝ} {n m k : ℕ} {P Q : Model},
    0 ≤ r → r ≤ 1 → t*r ≤ δ → ε ≤ 1/16 → 5*ε ≤ t*r →
    0 < β → β ≤ 1/16 → 0 < γ → γ ≤ 1/16 → k ≤ n → k ≤ m →
    |((-β)^n)⁻¹ * P.1.1 - 1| ≤ ε →
    (∃ z : Direction, ‖((-γ)^m)⁻¹ • Q.1.2.1 - z.val‖ ≤ ε) →
    RawSwitch d t r β ε (γ/β) k P Q →
    |P.1.2.2.1| ≤ D*β^k ∧ |Q.1.2.2.1| ≤ D*β^k := by
  have hcont := (Sample.smooth_quad d.B d.e).continuous
  obtain ⟨η,R,hη,_,habs⟩ := Closing.Gate.absorb d.geom hcont zero_le_one
  obtain ⟨D,hD⟩ := ((isCompact_Icc (a := (0:ℝ)) (b := 1)).prod
    (isCompact_closedBall (0:Concrete.V) R)).exists_bound_of_continuousOn
      Closing.Gate.read_smooth.continuous.continuousOn
  refine ⟨min 1 η,2+|D|,lt_min zero_lt_one hη,by linarith [abs_nonneg D],?_⟩
  intro t r ε β γ n m k P Q hr hr' ht he hd hb hb' hg hg' hn hm hp hq h
  obtain ⟨z,hz⟩ := hq
  obtain ⟨hrad,x,u,hshift,h₁,h₂,h₃,hf⟩ := h
  have hh : (-β)^k ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr hb.ne')
  have hε := (abs_nonneg _).trans hrad
  have hy := scalar_gate hb hb' hn he (by linarith : ε ≤ t*r) hp
  have hq' := (plane_gate z hb hg hg' hm he hd hrad hz).1
  rw [h₁,inv_mul_cancel_left₀ hh] at hy
  simp only [h₂,inv_smul_smul₀ hh] at hq'
  have h1 := ht.trans (min_le_left _ _)
  have h2 := ht.trans (min_le_right _ _)
  have hx : ‖x‖ ≤ R := by
    have hz' := gate_norm h1 hq'
    rw [abs_of_nonneg (norm_nonneg _)] at hz'
    apply habs x (gate_norm h1 hy) hz'
    refine hf.trans ?_
    rw [mul_add (t*r) (1+‖x‖) _]
    exact add_le_add (mul_le_mul_of_nonneg_right h1 (by positivity))
      (mul_le_mul_of_nonneg_right h2 (by positivity))
  have hread : ‖Closing.Gate.read r x‖ ≤ D :=
    hD (r,x) ⟨⟨hr,hr'⟩,by simpa only [mem_closedBall,dist_zero_right] using hx⟩
  let T := ((-β)^k)⁻¹*P.1.2.2.1
  let V := ((-β)^k)⁻¹*Q.1.2.2.1
  have hnear := read_error (T := T) (V := V) u x P Q hh hshift h₃
    (by unfold T; simpa only [sub_self,abs_zero] using hε)
    (by unfold V; simpa only [sub_self,abs_zero] using hε)
  have hpair := (norm_le_norm_sub_add (1-T,V) _).trans (add_le_add hnear hread)
  rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,max_le_iff] at hpair
  have ht' : |T| ≤ 2+|D| := by
    rw [abs_le]; constructor <;> linarith [abs_le.mp hpair.1,le_abs_self D]
  have hv' : |V| ≤ 2+|D| := by linarith [le_abs_self D,hpair.2]
  unfold T at ht'
  unfold V at hv'
  rw [abs_mul,abs_inv,abs_pow,abs_neg,abs_of_pos hb,inv_mul_le_iff₀ (by positivity)] at ht' hv'
  rw [mul_comm (2+|D|)]
  exact ⟨ht',hv'⟩

#print axioms terminal_bound
end Terminal


section Depth
open StripGate StripOrbit Filtration Carry
variable {Δ : ℝ} {d : Switch.Data Δ}

/-- The first scale is enough for all three comparisons. The cost
of the last two levels is absorbed in D before choosing r. -/
def DepthBound (d : Switch.Data Δ) (b δ D : ℝ) : Prop :=
    ∀ {t r ε β γ : ℝ} {n m i : ℕ} {P Q : Model},
    0 ≤ r → r ≤ 1 → t*r ≤ δ → ε ≤ 1/16 → 5*ε ≤ t*r →
    b/2 ≤ β → β ≤ 1/16 → 0 < γ → γ ≤ 1/16 → i+1 ≤ n → i+1 ≤ m →
    |((-β)^n)⁻¹ * P.1.1 - 1| ≤ ε →
    (∃ z : Direction, ‖((-γ)^m)⁻¹ • Q.1.2.1 - z.val‖ ≤ ε) →
    RawSwitch d t r β ε (γ/β) (i+1) P Q →
    ∀ k, i+1 ≤ k → k ≤ i+1+1+1 →
      |P.1.2.2.1| ≤ D*β^k ∧ |Q.1.2.2.1| ≤ D*β^k

theorem depth_bound (d : Switch.Data Δ) {b : ℝ} (hb : 0 < b) :
    ∃ δ D : ℝ, 0 < δ ∧ 0 < D ∧ DepthBound d b δ D := by
  obtain ⟨δ,D,hδ,hD,htm⟩ := terminal_bound d
  have hd := zero_lt_one.trans_le hD
  refine ⟨δ,D/(b/2)^2,hδ,by positivity,?_⟩
  intro t r ε β γ n m i P Q hr hr' ht he hc hβ hβ' hg hg' hn hm hp hq h k _ hk
  have hβ₀ : 0 < β := lt_of_lt_of_le (by positivity) hβ
  obtain ⟨hP,hQ⟩ := htm hr hr' ht he hc hβ₀ hβ' hg hg' hn hm hp hq h
  have hle : β^(i+1)*(b/2)^2 ≤ β^k := by
    have h' : (b/2)^2 ≤ β^2 := pow_le_pow_left₀ (by positivity) hβ _
    refine (mul_le_mul_of_nonneg_left h' (by positivity : 0 ≤ β^(i+1))).trans ?_
    rw [← pow_add]
    exact pow_le_pow_of_le_one hβ₀.le (by linarith) hk
  have hd' : D*β^(i+1) ≤ D/(b/2)^2*β^k := by
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity),mul_assoc]
    exact mul_le_mul_of_nonneg_left hle hd.le
  exact ⟨hP.trans hd',hQ.trans hd'⟩

theorem modulus_two {i k : ℕ} {ρ ε : ℝ} (he : ε ≤ 1/16) (hp : 0 ≤ ρ)
    (ha : |ρ-1| ≤ ε) (h : |ρ^(i+1)-1| ≤ ε)
    (hi : i+1 ≤ k) (hk : k ≤ i+1+1+1) : ρ^k ≤ 2 := by
  have h₁ : ρ ≤ 17/16 := by linarith [abs_le.mp ha]
  have h₂ : ρ^(i+1) ≤ 17/16 := by linarith [abs_le.mp h]
  have h₃ : ρ^(i+1+1) ≤ 17/16*(17/16) := by
    rw [pow_succ]
    exact mul_le_mul h₂ h₁ hp (by norm_num)
  have h₄ : ρ^(i+1+1+1) ≤ 17/16*(17/16)*(17/16) := by
    rw [pow_succ]
    exact mul_le_mul h₃ h₁ hp (by norm_num)
  rcases (show k = i+1 ∨ k = i+1+1 ∨ k = i+1+1+1 by omega) with rfl|rfl|rfl <;> linarith

#print axioms depth_bound
end Depth


section Steps
open StripGate Finset Filtration Carry
variable {Δ b s t ε β γ A B D δ : ℝ} {d : Switch.Data Δ}
    {n m i k : ℕ} {P Q : ℕ → Model}

/-- Clock entrances, drift budgets, and single-step estimates.
The plane phase may vary with the perturbation. -/
def ClockSteps (P Q : ℕ → Model) (β γ ε : ℝ) (n m : ℕ) : Prop :=
  ∃ (O : Concrete.Z ≃ₗᵢ[ℝ] Concrete.Z) (w u : Closing.Passage.Seq) (η ξ : ℝ),
    0 ≤ η ∧ 0 ≤ ξ ∧
    |(P 0).1.1-1| + η/β * (∑ j ∈ range n, w j) ≤ ε ∧
    ‖zRead (Q 0).1.2.1 - zRead Local.e‖ + ξ/γ * (∑ j ∈ range m, u j) ≤ ε ∧
    (∀ j < n, |(P (j+1)).1.1 - (-β)*(P j).1.1| ≤ η*β^j*w j) ∧
    (∀ j < m, ‖zRead (Q (j+1)).1.2.1 - (-γ) • O (zRead (Q j).1.2.1)‖ ≤ ξ*γ^j*u j)

theorem ClockSteps.clocks (h : ClockSteps P Q β γ ε n m) (hb : 0 < β) (hg : 0 < γ) :
    |((-β)^n)⁻¹ * (P n).1.1 - 1| ≤ ε ∧
    ∃ z : Direction, ‖((-γ)^m)⁻¹ • (Q m).1.2.1 - z.val‖ ≤ ε := by
  obtain ⟨O,w,u,η,ξ,he,hd,hp,hq,hp',hq'⟩ := h
  have h₁ := clock_end (n := n) (ε := ε) (LinearIsometryEquiv.refl ℝ ℝ)
    (fun j => (P j).1.1) 1 w hb he hp hp'
  have h₂ := clock_end (n := m) (ε := ε) O (fun j => zRead (Q j).1.2.1)
    (zRead Local.e) u hg hd hq hq'
  obtain ⟨z,hz⟩ := phase O m
  rw [← hz] at h₂
  change ‖((-β)^n)⁻¹ • (P n).1.1 - id^[n] (1 : ℝ)‖ ≤ ε at h₁
  rw [Function.iterate_id] at h₁
  exact ⟨h₁,z,(EuclideanClock.sup_le _).trans h₂⟩

/-- Weak scalar error budget and single-step estimates. D is the
precomputed uniform constant from depth_bound. No endpoint inequality
is included in this predicate. -/
def WeakSteps (P : ℕ → Model) (A γ D ε : ℝ) (n : ℕ) : Prop :=
  ∃ (w : Closing.Passage.Seq) (R η σ : ℝ), 0 ≤ η ∧ 0 ≤ σ ∧
    A*σ < γ ∧ 0 ≤ R ∧ (∀ j < n, 0 ≤ w j) ∧ ∑ j ∈ range n, w j ≤ R ∧ η*R ≤ 1/2 ∧
    (∀ j < n, |(P (j+1)).1.2.2.1 - (-A)*(P j).1.2.2.1| ≤
      η*(w j*|(P j).1.2.2.1| + γ^j*σ^(n-j))) ∧
    Real.exp (2*η*R) * (2*η*(R*D + 2*((A*σ/γ)/(1-A*σ/γ)))) ≤ ε

theorem WeakSteps.propagate (h : WeakSteps P A γ D ε n) (ha : 1 ≤ A)
    (hb : 0 < β) (hg : 0 < γ) (hg' : γ ≤ 1)
    (hn : k ≤ n) (hq : (γ/β)^k ≤ 2) (hT : |(P n).1.2.2.1| ≤ D*β^k) :
    |(-A)^n*(P 0).1.2.2.1-(P n).1.2.2.1| ≤ β^k*ε := by
  obtain ⟨w,R,η,σ,he,hs,hσ,hR,hw,hr,ht,h',hε⟩ := h
  exact weak_passage (fun j => (P j).1.2.2.1) w ha he hb hg hg' hs hσ hR hw hr ht h'
    hn hq hT hε

structure PassageSteps (P Q : ℕ → Model) (β γ A B D ε : ℝ) (n m : ℕ) : Prop where
  clocks : ClockSteps P Q β γ ε n m
  forward : WeakSteps P A β D ε n
  backward : WeakSteps Q B γ D ε m
  psmall : (β/A)*(D+ε) ≤ 1/128
  qsmall : (β/B)*(D+ε) ≤ 1/128

theorem at_ends_of_steps {f : Global.Diff} {C : Frame f} {g : Global.Diff}
    {x : M} {v : Visit} (hd : DepthBound d b δ D) (h : Tuned d b s t ε)
    (ht : t*s^4 ≤ δ) (hb : 0 < b) (hβ : b/2 ≤ β) (hβ' : β ≤ 1/16)
    (hγ : 0 < γ) (hγ' : γ ≤ 1/16) (ha : 1 ≤ A) (hc : 1 ≤ B)
    (hr : |γ/β-1| ≤ s^9) (hn : i+1 ≤ v.1) (hm : i+1 ≤ v.2)
    (hs : PassageSteps (pPath C g x) (qPath C g x v) β γ A B D ε v.1 v.2)
    (hraw : RawSwitch d t (s^4) β ε (γ/β) (i+1)
      (pPath C g x v.1) (qPath C g x v v.2)) :
    AtEnds C g β γ A B ε i x v := by
  have hβ₀ : 0 < β := lt_of_lt_of_le (by positivity) hβ
  obtain ⟨hp,hq⟩ := hs.clocks.clocks hβ₀ hγ
  have hT := hd (pow_nonneg h.pos.le 4) (pow_le_one₀ h.pos.le h.size) ht h.small h.clock
    hβ hβ' hγ hγ' hn hm hp hq hraw
  have hρ : |γ/β-1| ≤ ε := by linarith [h.radial,abs_nonneg (γ/β-1)]
  have hε (j : ℕ) (hj : i+1 ≤ j) (hj' : j ≤ i+1+1+1) (hn' : j ≤ v.1) (hm' : j ≤ v.2) :=
    And.intro
      (hs.forward.propagate ha hβ₀ hβ₀ (by linarith) hn'
        (by rw [div_self hβ₀.ne',one_pow]; norm_num) (hT j hj hj').1)
      (hs.backward.propagate hc hβ₀ hγ (by linarith) hm'
        (modulus_two h.small (by positivity) hρ hraw.1 hj hj') (hT j hj hj').2)
  refine ⟨?_,?_⟩
  · intro j hj hj' hn' hm' _
    refine ⟨hp,hq,?_⟩
    intro h₁ h₂
    have h₃ := hε j hj (by omega) hn' hm'
    exact ⟨by simpa only [h₁] using h₃.1,by simpa only [h₁,h₂] using h₃.2⟩
  · intro hdeep
    simp only [high,decide_eq_true_eq] at hdeep
    have h₁ := hT (i+1+1+1) (by omega) le_rfl
    have h₂ := hε (i+1+1+1) (by omega) le_rfl (by omega) (by omega)
    exact ⟨D,h₂.1,h₁.1,h₂.2,h₁.2,hs.psmall,hs.qsmall⟩

#print axioms ClockSteps.clocks
#print axioms WeakSteps.propagate
#print axioms at_ends_of_steps
end Steps


section Actual
open Filtration Carry StripGate StripOrbit Mixed.Frame Local.Split
variable {Δ b R s σ l δ t ε τ D : ℝ} {K : Set Concrete.V} {d : Switch.Data Δ}
    (a : Fold.Family d b R s σ l δ K) (p : Fold.Rect s)

def StepTest (C : Frame (nominal a p)) (t D ε : ℝ) : Prop :=
  ∀ (c : Solution a p C) (β θ ratio : Global.Diff → ℝ), ∀ᶠ g : Global.Diff in 𝓝 (nominal a p),
    b/2 ≤ β g → β g ≤ 1/16 → |ratio g-1| ≤ s^9 →
    ∀ (γ A B : ℝ), 0 < γ → γ ≤ 1/16 → ratio g = γ/β g → 1 ≤ A → 1 ≤ B →
    ∀ root ∈ (a.member p).regions.O, ∀ vs,
    OrbitList (g : M → M) (a.member p).regions root vs →
    ∀ i : ℕ, c.good β θ ratio g i 0 → ∀ x v,
    Retained (g : M → M) (a.member p).regions i root x v →
    PassageSteps (pPath C g x) (qPath C g x v) (β g) γ A B D ε v.1 v.2 →
    StripOrbit.Estimates d (g : M → M) (readings C g) t (s^4) (β g/A) (β g/B) (i+1) x v

/-- The windows are fixed before choosing the frame, so the choice can
also enforce the weak scalar and conformal plane clock normalizations. -/
theorem steps_on_windows (hd : DepthBound d b τ D) (h : Tuned d b s t ε) (hτ : t*s^4 ≤ τ)
    (hl : a.r.lam < σ) (hu : σ ≤ 1)
    (hr : σ ≤ (b/2)^2) (hb : R * σ ≤ s^9/3 * (b/2)^2) :
    ∃ w : Windows (form a p) R, ∀ C : Frame (nominal a p),
      Saddle.RegularAt (nominal a p) (fun g => ⇑(C.P g)) →
      Saddle.RegularAt (nominal a p) (fun g => ⇑(C.Q g).symm) →
      (∀ᶠ g : Global.Diff in 𝓝 (nominal a p),
        Invariant C g w.L ((form a p).step 3 '' w.U)) →
      StepTest a p C t D ε := by
  obtain ⟨w,hw⟩ := moving_windows a p
  refine ⟨w,?_⟩
  intro C hP hQ hi₀ c β θ ratio
  have ht := tail_bound a p C β w.hp w.hq w.ip w.iq w.cp (q_convex _ w.cq)
    hP hQ hl hu (zero_le_one.trans a.radius) hr hb
  filter_upwards [hi₀,hw C hP,ht,periodic_gate c h hP β θ ratio,
    periodic_raw c h hP β θ ratio] with g hv hg htail hgate hraw
  intro hβ hβ' hratio γ A B hγ hγ' hrat hA hB root hx vs ho i hi x v hret hsteps
  have hb₀ : 0 < b := a.rate ▸ a.r.hb
  have hb' : 0 < β g := lt_of_lt_of_le (by positivity) hβ
  have hh := hret.2.1
  simp only [high,decide_eq_true_eq] at hh
  obtain ⟨hp,hq,hQ₀⟩ := stays (hg root hx vs ho) hret
  have hP₀ : ‖(pPath C g x 0).2‖ ≤ R := by
    have hu' := (w.ip (hp 0 (by omega)).1).2.2
    exact (norm_snd_le ((pPath C g x 0).1.2.2,(pPath C g x 0).2)).trans hu'.le
  have hstrong := htail hβ (w.planes hv) i v.1 v.2 (by omega) (by omega) _ _ hp hq hP₀ hQ₀
  rw [q_terminal] at hstrong
  have htest := hgate hβ hβ' hratio (atSwitch g x v) (on_switch hx ho hret)
    i v.1 v.2 0 hi hstrong
  have hs := hraw hβ hβ' hratio (atSwitch g x v) (on_switch hx ho hret)
    i 0 hi hstrong (i+1) le_rfl (by omega)
  have hend := at_ends_of_steps (i := i) hd h hτ hb₀ hβ hβ' hγ hγ' hA hB
    (by rw [← hrat]; exact hratio) (by omega) (by omega) hsteps
    (by rw [q_terminal,← hrat]; exact hs)
  refine ⟨?_,?_⟩
  · intro k hk hk' hn hm hf
    have hE := hend.1 k hk hk' hn hm hf
    rw [q_terminal] at hE
    exact htest k hk hk' hn hm γ A B _ _ hγ hγ' hrat
      (zero_lt_one.trans_le hA) (zero_lt_one.trans_le hB) hE
  · intro hz
    obtain ⟨D,h₁,h₂,h₃,h₄,h₅,h₆⟩ := hend.2 hz
    simp only [high,decide_eq_true_eq] at hz
    exact ⟨deep_bound hA hb' (by omega) h₁ h₂ h₅,deep_bound hB hb' (by omega) h₃ h₄ h₆⟩

theorem actual_steps (hd : DepthBound d b τ D) (h : Tuned d b s t ε) (hτ : t*s^4 ≤ τ)
    (hab : Separated a.r) (hl : a.r.lam < σ) (hu : σ ≤ 1)
    (hr : σ ≤ (b/2)^2) (hb : R * σ ≤ s^9/3 * (b/2)^2) :
    ∃ C : Frame (nominal a p), Saddle.RegularAt (nominal a p) (fun g => ⇑(C.P g)) ∧
      Saddle.RegularAt (nominal a p) (fun g => ⇑(C.Q g).symm) ∧ StepTest a p C t D ε := by
  obtain ⟨w,hw⟩ := steps_on_windows a p hd h hτ hl hu hr hb
  obtain ⟨C,hP,hQ,hi₀⟩ := moving_planes (a.member p) a.base w.hp w.hq w.ip w.iq hab
  exact ⟨C,hP,hQ,hw C hP hQ hi₀⟩

theorem all_small_steps (d : Switch.Data Δ) (hb : 0 < b) (hb' : b < 1/100) :
    ∃ τ D : ℝ, 0 < τ ∧ 0 < D ∧ ∀ {s t ε : ℝ}, Tuned d b s t ε → t*s^4 ≤ τ →
    ∀ (R δ : ℝ) (K : Set Concrete.V),
    ∀ᶠ σ : ℝ in 𝓝[>] 0, ∀ l ∈ Ioo 0 σ, ∀ a : Fold.Family d b R s σ l δ K,
      ∀ p : Fold.Rect s, ∃ C : Frame (nominal a p), StepTest a p C t D ε := by
  obtain ⟨τ,D,hτ,hD,hd⟩ := depth_bound d hb
  refine ⟨τ,D,hτ,hD,?_⟩
  intro s t ε h ht R δ K
  filter_upwards [Fold.saddle_rates d hb hb' h.pos R δ K] with σ hσ l hl a p
  obtain ⟨hs',hl',hu,hr,hm⟩ := hσ l hl a
  obtain ⟨C,_,_,he⟩ := actual_steps a p hd h ht hs' hl' hu hr hm
  exact ⟨C,he⟩

#print axioms steps_on_windows
#print axioms actual_steps
#print axioms all_small_steps
end Actual

end Closing.StripPeriodic
