module

public import ClosingVerification.CarryObserved
public import ClosingVerification.Twelve
public import ClosingVerification.CarryTrace

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [des : Closing.Design] [fig : Closing.OvalData]

/-! Supply the sign, quartic and Taylor estimates directly from the ovals
of Proposition 2.2. All bounds are uniform over the twelve labels. -/
namespace Closing.CarryImprovement
open DigitsReal Filter Topology Oval
noncomputable section

def gamma0 (τ : ℝ) (i : Fin 3) := Contact.gamma (kind i) / τ

theorem oval_jet {Δ τ : ℝ} (i : Label) (h : Properties Δ τ i) :
    ∃ A > (0:ℝ), ∀ᶠ y : Plane in 𝓝 0, y ∈ component τ i →
    |y.2 - (gamma0 τ i.1 * kappa i.2) * y.1^4| ≤ A * |y.1|^5 := by
  obtain ⟨_,f,_,_,hgraph,ho⟩ := h.contact
  obtain ⟨A,hA,hO⟩ := ho.exists_pos
  have hp : Tendsto (fun y : Plane => y.1) (𝓝 0) (𝓝 0) := continuous_fst.tendsto _
  refine ⟨A,hA,?_⟩
  filter_upwards [hgraph,hp.eventually hO.bound] with y he hy hm
  change ‖f y.1 - Contact.gamma (kind i.1)*(kappa i.2/τ)*y.1^4‖ ≤ A*‖y.1^5‖ at hy
  rw [he.mp hm,Real.norm_eq_abs,Real.norm_eq_abs,abs_pow] at hy
  rw [show gamma0 τ i.1 * kappa i.2 = Contact.gamma (kind i.1)*(kappa i.2/τ)
        by unfold gamma0; ring]
  exact hy

structure OvalBounds (B ρ τ : ℝ) : Prop where
  large : 16 ≤ B
  pos : 0 < ρ
  lower : ∀ i, 4 ≤ B * gamma0 τ i
  upper : ∀ i e, 2 * |gamma0 τ i * kappa e| ≤ B
  jet : ∀ (i : Label) (y : Plane), y ∈ component τ i →
    |y.1| ≤ ρ → |y.2| ≤ 4*ρ →
    |y.2 - (gamma0 τ i.1 * kappa i.2) * y.1^4| ≤ (B/2) * |y.1|^5

theorem oval_constants {Δ τ : ℝ} (ht : 0 < τ) (h : ∀ i, Properties Δ τ i) :
    ∀ᶠ B in atTop, ∃ ρ, OvalBounds B ρ τ := by
  choose A hA ha using fun i => oval_jet i (h i)
  have hj : ∀ᶠ y : Plane in 𝓝 0, ∀ i, y ∈ component τ i →
      |y.2 - (gamma0 τ i.1 * kappa i.2) * y.1^4| ≤ A i * |y.1|^5 :=
    eventually_all.mpr ha
  obtain ⟨r,hr,hh⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hj
  have hA' : ∀ᶠ B : ℝ in atTop, ∀ i, 2*A i ≤ B := eventually_all.mpr fun i => eventually_ge_atTop _
  have hU : ∀ᶠ B : ℝ in atTop, ∀ i e, 2 * |gamma0 τ i * kappa e| ≤ B :=
    eventually_all.mpr fun i => eventually_all.mpr fun e => eventually_ge_atTop _
  have hL : ∀ᶠ B : ℝ in atTop, ∀ i, 4 ≤ B * gamma0 τ i := by
    refine eventually_all.mpr fun i => ?_
    have hg : 0 < gamma0 τ i := div_pos (h (i,0)).contact.1 ht
    exact (eventually_ge_atTop (4 / gamma0 τ i)).mono fun B hB => (div_le_iff₀ hg).mp hB
  filter_upwards [eventually_ge_atTop (16:ℝ),hA',hU,hL] with B hB hb hu hl
  refine ⟨r/4,hB,by positivity,hl,hu,?_⟩
  intro i y hy hx h2
  have hs : y ∈ Metric.closedBall (0:Plane) r := by
    rw [Metric.mem_closedBall,dist_zero_right,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
    exact max_le (by linarith) (by linarith)
  exact (hh hs i hy).trans (mul_le_mul_of_nonneg_right (by linarith [hb i]) (by positivity))

/-- One measured round of each type. Its point y i e is in the actual
plane component. p i is the positive coefficient of the oval height.
Only link and observation estimates are included in this structure. -/
structure Measured (τ B θ : ℝ) (d : V) (b shift : Three) where
  P : Three
  p : Three
  a : ℝ
  y : Fin 3 → Fin 4 → Plane
  mem : ∀ i e, y i e ∈ component τ (i,e)
  hb : ∀ i, |b i| ≤ B * θ
  hs : ∀ i, |shift i| ≤ B * θ
  hp : ∀ i, |P i - 1| ≤ B * θ^3
  weight : ∀ i, 1/4 ≤ p i ∧ p i ≤ 2
  slope_bound : |a| ≤ B * θ^2
  equation : ∀ e, |intercept d b P + a * digit e + ∑ i, p i * (y i e).2| ≤ B * θ^4
  coord : ∀ i e, |(y i e).1 - offset d b shift i| ≤
    B * (θ^2 + ∑ j, |p j * (y j e).2|)

variable {Δ τ B ρ θ : ℝ} {d : V} {b shift : Three}

def from_ovals (h : ∀ i, Properties Δ τ i) (hB : OvalBounds B ρ τ)
    (m : Measured τ B θ d b shift) : Observed B ρ θ d b shift := by
  have hpos (i) : 0 < m.p i := by linarith [(m.weight i).1]
  have hs (i e) := (h (i,e)).sign (m.y i e) (m.mem i e)
  have hneg (e) (he : centered e < 0) (i) : m.p i * (m.y i e).2 ≤ 0 := by
    apply mul_nonpos_of_nonneg_of_nonpos (hpos i).le
    rcases hs i e with h0|hh
    · simp [h0]
    · by_contra! h'
      exact (not_lt.mpr (mul_nonpos_of_nonpos_of_nonneg he.le h'.le)) hh
  have hnonneg (e) (he : 0 ≤ centered e) (i) : 0 ≤ m.p i * (m.y i e).2 := by
    apply mul_nonneg (hpos i).le
    rcases hs i e with h0|hh
    · simp [h0]
    · by_contra! h'
      exact (not_lt.mpr (mul_nonpos_of_nonneg_of_nonpos he h'.le)) hh
  refine ⟨m.P,fun i => m.p i * gamma0 τ i,m.a,fun i e => (m.y i e).1,
    fun i e => m.p i * (m.y i e).2,m.hb,m.hs,m.hp,?_,?_,m.slope_bound,m.equation,
    hneg 0 (by
      have h := kappa_zero
      unfold kappa at h
      by_contra! he
      linarith [inv_nonneg.mpr (mul_nonneg he (sq_nonneg (1+centered 0 ^ 2))) ]),
    hnonneg 3 (by
      have h := kappa_three
      unfold kappa at h
      by_contra! he
      linarith [inv_nonpos.mpr (mul_nonpos_of_nonpos_of_nonneg he.le (sq_nonneg (1+centered 3 ^ 2)))]),?_,?_,?_,?_⟩
  · intro i
    have h' := mul_le_mul_of_nonneg_left (hB.lower i) (hpos i).le
    linarith [(m.weight i).1]
  · intro i e
    rw [mul_assoc,abs_mul,abs_of_pos (hpos i)]
    exact (mul_le_mul_of_nonneg_right (m.weight i).2 (abs_nonneg _)).trans (hB.upper i e)
  · intro e
    rcases lt_or_ge (centered e) 0 with he | he
    · exact Or.inl (hneg e he)
    · exact Or.inr (hnonneg e he)
  · intro i e
    have hb := (h (i,e)).bound (m.y i e) (m.mem i e)
    have hw : 4 ≤ B * m.p i := by
      linarith [mul_le_mul_of_nonneg_right hB.large (hpos i).le,(m.weight i).1]
    rw [abs_mul,abs_of_pos (hpos i),← mul_assoc]
    exact hb.trans (mul_le_mul_of_nonneg_right hw (abs_nonneg _))
  · exact m.coord
  · intro i e h1 h2
    rw [abs_mul,abs_of_pos (hpos i)] at h2
    have he : |(m.y i e).2| ≤ 4*ρ := by
      linarith [mul_le_mul_of_nonneg_right (m.weight i).1 (abs_nonneg (m.y i e).2)]
    have hj := hB.jet (i,e) (m.y i e) (m.mem i e) h1 he
    rw [mul_assoc (m.p i),mul_assoc (m.p i),← mul_sub,abs_mul,abs_of_pos (hpos i)]
    have hb : 0 ≤ B := by linarith [hB.large]
    dsimp at hj
    linarith [mul_le_mul_of_nonneg_left hj (hpos i).le,
      mul_le_mul_of_nonneg_right (m.weight i).2 (show 0 ≤ B*|(m.y i e).1|^5 by positivity)]

theorem measured_rounds (ht : 0 < τ) (h : ∀ i, Properties Δ τ i) :
    ∀ᶠ B in atTop, ∀ᶠ θ in 𝓝[>] (0:ℝ), ∀ d b shift,
      Measured τ B θ d b shift → Rounds (roundConstant B) θ d b shift := by
  filter_upwards [oval_constants ht h] with B hb
  obtain ⟨ρ,hB⟩ := hb
  filter_upwards [uniform_rounds (by linarith [hB.large] : 1 ≤ B) hB.pos] with θ hh d b shift m
  exact hh d b shift (from_ovals h hB m)

#print axioms oval_constants
#print axioms measured_rounds
end
end Closing.CarryImprovement

