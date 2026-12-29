module

public import ClosingVerification.StripOrbit
public import ClosingVerification.LocalReduction

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [des : Closing.Design] [fig : Closing.OvalData]

/-! Assembly from pointwise clock estimates on the actual periodic orbits.
Choose the clock tolerance before any scalar scales. The same tolerance
works at all depths and for all the tuning parameters. -/
noncomputable section
set_option maxHeartbeats 1200000
open Filter Set Topology
namespace Closing.Fold
open Local Global Filtration StripOrbit
variable {Δ b R s σ l δ A t : ℝ} {K : Set Concrete.V} {d : Switch.Data Δ}
    (a : Family d b R s σ l δ K)

/-- A single seed for every visit and every depth. -/
structure ClockSeed (p : Rect s) where
  β : Global.Diff → ℝ
  θ : Global.Diff → ℝ
  ratio : Global.Diff → ℝ
  nominal : β (Mixed.nominal a p) = b ∧ θ (Mixed.nominal a p) = Local.phase ∧
    ratio (Mixed.nominal a p) = 1
  varies : ContinuousAt β (Mixed.nominal a p) ∧ ContinuousAt θ (Mixed.nominal a p) ∧
    ContinuousAt ratio (Mixed.nominal a p)

/-- The scalar clocks and link estimates refer to actual visits and
intervening segments of the original orbit. -/
def ClockBounds (p : Rect s) (t A : ℝ) {C : Mixed.Frame (Mixed.nominal a p)}
    (c : Mixed.Verified a p C) : Prop :=
  ∃ z : ClockSeed a p, ∀ᶠ g : Global.Diff in 𝓝 (Mixed.nominal a p),
    ∀ x ∈ (a.member p).regions.O, ∀ vs,
      OrbitList (g : Global.M → Global.M) (a.member p).regions x vs →
      ∃ (P Q : ℝ) (u : Filtration.Readings Global.M) (w : ℕ → Window.LinkScalars),
        0 < P ∧ 0 < Q ∧ |P/s^4-1| ≤ 1/1024 ∧ |Q/s^4-1| ≤ 1/1024 ∧
        OrbitEstimates d t A s (c.recentered.seed (s^4) z.β z.θ z.ratio g)
          (g : Global.M → Global.M) (a.member p).regions x vs u P Q w

/-- This implication has a single uniform tolerance, even when the
unperturbed map and the chosen local inverse vary. -/
def ClockTest (d : Switch.Data Δ) (t : ℝ) : Prop :=
  ∀ (A s : ℝ), 0 < s → s^4 ≤ 1/1024 → ∀ (u : Switch.Seed),
    ∀ (P Q : ℝ), 0 < P → 0 < Q → |P/s^4-1| ≤ 1/1024 → |Q/s^4-1| ≤ 1/1024 →
    ∀ (g : Global.M → Global.M) (D : Regions Global.M) x vs, OrbitList g D x vs →
    ∀ c w, OrbitEstimates d t A s u g D x vs c P Q w →
      StripStep.RawLocal d A s (1/10000) u vs w

theorem clock_readings {p : Rect s} {C : Mixed.Frame (Mixed.nominal a p)}
    {c : Mixed.Verified a p C} (ht : ClockTest d t) (hs : s^4 ≤ 1/1024)
    (h : ClockBounds a p t A c) : Nonempty (OrbitReadings a p A (1/10000) c) := by
  obtain ⟨z,hg⟩ := h
  refine ⟨⟨z.β,z.θ,z.ratio,z.nominal,z.varies,?_⟩⟩
  filter_upwards [hg] with g he x hx vs hv
  obtain ⟨P,Q,u,w,hP,hQ,hP',hQ',ho⟩ := he x hx vs hv
  exact ⟨w,ht A s a.scale.pos hs _ P Q hP hQ hP' hQ' _ _ _ _ hv u w ho⟩

structure StripEstimates (t A : ℝ) where
  scalar : Tuning.Sequence
  ok : ℕ → Tuning.Point → Prop
  mark : ∀ p ∈ Tuning.parameterBox (s^10),
    scalar 0 p = firstDisplacement (s^4) p ∧ ok 0 p
  cont : ∀ n, ContinuousOn (Tuning.pairs scalar n)
    (Tuning.admissible (s^4) (s^10) scalar ok n)
  localStep : ∀ n, ∀ p ∈ Tuning.admissible (s^4) (s^10) scalar ok (n+1),
    (∀ x ∈ Tuning.intervals (s^4), ∃ (j : Cells) (P : Tuning.Passages) (η : ℝ),
      j.Certified (s^4) (s^10) η (scalar n p) P x ∧
      scalar (n+1) p =ᶠ[𝓝 x] j.next (s^4)) ∧ ok (n+1) p
  limits : ∀ p : Rect s, (∀ n, Tuning.pairs scalar n p.val ∈ Tuning.parameterBox (s^10) ∧
    Tuning.Tangent (s^4) (s^10) (scalar n p.val) ∧ ok n p.val) →
    Nonempty (a.CellSystem p) ∧ ∃ C : Mixed.Frame (Mixed.nominal a p),
      ∀ c : Mixed.Verified a p C, ClockBounds a p t A c

theorem local_of_strip (ht : ClockTest d t) (hs : s^4 ≤ 1/1024)
    (h : StripEstimates a t A) : Nonempty (LocalEstimates a A (1/10000)) := by
  refine ⟨⟨h.scalar,h.ok,h.mark,h.cont,h.localStep,?_⟩⟩
  intro p hp
  obtain ⟨hm,C,hc⟩ := h.limits p hp
  exact ⟨hm,C,fun c => clock_readings a ht hs (hc c)⟩

def StripInputs (d : Switch.Data Δ) : Prop :=
  ∀ t : ℝ, 0 < t → ∃ b : ℝ, 0 < b ∧ b < 1/100 ∧
    ∀ᶠ R : ℝ in atTop, ∀ K : Set Concrete.V, IsCompact K →
    ∀ δ : ℝ, Tolerance (equations d) K δ →
    ∀ᶠ A in atTop, ∀ᶠ s : ℝ in 𝓝[>] 0, ∀ᶠ σ : ℝ in 𝓝[>] 0,
    ∃ l ∈ Ioo 0 σ, ∀ a : Family d b R s σ l δ K, Nonempty (StripEstimates a t A)

theorem local_inputs_of_strip (hΔ : Δ ≤ 1/1024) (h : StripInputs d) :
    LocalInputs d (1/10000) := by
  obtain ⟨t,ht,htest⟩ := StripOrbit.rawLocal (X := Global.M) d hΔ
  obtain ⟨b,hb,hb',hr⟩ := h t ht
  refine ⟨b,hb,hb',?_⟩
  filter_upwards [hr] with R hR K hK δ hδ
  filter_upwards [hR K hK δ hδ] with A hA
  have hsmall : ∀ᶠ s : ℝ in 𝓝[>] 0, s^4 ≤ 1/1024 :=
    (((continuous_id.pow 4 : Continuous (fun s : ℝ => s^4)).tendsto 0).eventually
      (eventually_le_nhds (show (0:ℝ)^4 < 1/1024 by norm_num))).filter_mono nhdsWithin_le_nhds
  filter_upwards [hA,hsmall] with s hs hs'
  filter_upwards [hs] with σ hσ
  obtain ⟨l,hl,hf⟩ := hσ
  refine ⟨l,hl,fun a => ?_⟩
  obtain ⟨v⟩ := hf a
  exact local_of_strip a htest hs' v

#print axioms clock_readings
#print axioms local_of_strip
#print axioms local_inputs_of_strip


section Initial
variable {Y : Type} [TopologicalSpace Y] {y : Y}

theorem compact_intervals (r : ℝ) : IsCompact (Tuning.intervals r) := by
  let I := Icc (-(21/10) : ℝ) (21/10)
  have he : Tuning.intervals r = ⋃ j : Fin 4, cell r j '' I := by
    ext z
    constructor
    · rintro ⟨j,u,hu,rfl⟩
      exact mem_iUnion.mpr ⟨j,u,abs_le.mp hu,rfl⟩
    · intro h
      obtain ⟨j,u,hu,rfl⟩ := mem_iUnion.mp h
      exact ⟨j,u,abs_le.mpr hu,rfl⟩
  rw [he]
  exact isCompact_iUnion fun j => (isCompact_Icc.image (show Continuous (cell r j) by
    unfold cell
    fun_prop))

/-- The scalar link at depth one is jointly continuous in the
perturbation and the scalar, at nominal points only. Its nominal formula
gives a uniform bound on all four intervals of the tuned parameter. -/
theorem initial_perturbed (hs : 0 < s) (hs' : s ≤ 1/32) (p : Rect s)
    (F : Y → ℝ → ℝ)
    (hn : ∀ x ∈ Tuning.intervals (s^4), F y x = x + firstDisplacement (s^4) p.val x)
    (hc : ∀ x ∈ Tuning.intervals (s^4),
      ContinuousAt (fun z : Y × ℝ => F z.1 z.2) (y,x)) :
    ∀ᶠ g in 𝓝 y, Window.SmallLinks (1/10000) (displacement (s^4) (F g)) := by
  have halt : ∀ᶠ g in 𝓝 y, ∀ x ∈ Tuning.intervals (s^4),
      |F g x - (x + p.val.1 + p.val.2*x)| ≤ s^4/20000 := by
    apply (compact_intervals _).eventually_forall_of_forall_eventually
    intro x hx
    have h : ContinuousAt (fun z : Y × ℝ => |F z.1 z.2 - (z.2 + p.val.1 + p.val.2*z.2)|)
        (y,x) := ((hc x hx).sub (by fun_prop)).abs
    exact h.eventually (eventually_le_nhds (by
      dsimp only
      rw [hn x hx, first_formula hs,← add_assoc,sub_self,abs_zero]
      positivity))
  exact halt.mono fun g hg => StripOrbit.initial hs hs' p.val p.property (F g) hg

theorem rate_near (hs : 0 < s) {P : Y → ℝ} (hp : P y = s^4) (hc : ContinuousAt P y) :
    ∀ᶠ g in 𝓝 y, 0 < P g ∧ |P g/s^4-1| ≤ 1/1024 := by
  have h : ContinuousAt (fun g => |P g/s^4-1|) y :=
    ((hc.div_const _).sub continuousAt_const).abs
  refine (hc.eventually (lt_mem_nhds (by rw [hp]; positivity))).and ?_
  exact h.eventually (eventually_le_nhds (by
    dsimp only
    rw [hp,div_self (by positivity : s^4 ≠ 0),sub_self,abs_zero]
    norm_num))

#print axioms compact_intervals
#print axioms initial_perturbed
#print axioms rate_near
end Initial


section Links
open Function
variable {X : Type}

/-- For the initial gap the estimate is on the unnormalized clock.
Every subsequent gap has its two adjacent retained visits. Only
conditions on accessible levels are imposed. -/
def LinkBounds (d : Switch.Data Δ) (t A s : ℝ) (a : Switch.Seed)
    (g : X → X) (D : Regions X) (root : X) (vs : List Carry.Visit)
    (c : Filtration.Readings X) (P Q : ℝ) (F : ℕ → ℝ → ℝ) : Prop :=
  let w := fun n => displacement (s^4) (F n)
  (∀ y b, Retained g D 0 root y b →
      c.v y / Q ∈ Tuning.intervals (s^4) →
      |c.t (g y) - P*(1-F 0 (c.v y/Q))| ≤ P*s^4/1024) ∧
  ∀ i, StripStep.Ready s (1/10000) a vs w i →
    let x := Switch.atLevel s a i 0
    (0 < i → ∀ u v, Retained g D i root u v → ∀ y b,
      Gap g D i (g^[duration v] u) y → Retained g D i root y b →
      let z := leave c Q (i+1) (g^[duration v] u)
      z ∈ Tuning.intervals (s^4) → |enter g c P (i+1) y - F i z| ≤ s^4/1024) ∧
    (∀ u v, Retained g D i root u v → StripOrbit.Estimates d g c t (s^4) P Q (i+1) u v) ∧
    Nonempty (StripStep.Readings d.τ A s x (Window.centerD (w i))) ∧
    Nonempty (StripStep.Comparison d.response A s x (Window.centerD (w i))
      (Window.weightedD (Window.centerD (w (i+1))))) ∧
    StripStep.EndData Δ (w (i+1))

theorem orbit_estimates_of_links {g : X → X} {D : Regions X} {x : X}
    {vs : List Carry.Visit} {z : Switch.Seed} {c : Filtration.Readings X}
    {P Q : ℝ} {F : ℕ → ℝ → ℝ} (hs : 0 < s) (hp : 0 < P)
    (h₀ : Window.SmallLinks (1/10000) (displacement (s^4) (F 0)))
    (h : LinkBounds d t A s z g D x vs c P Q F) :
    OrbitEstimates d t A s z g D x vs c P Q (fun n => displacement (s^4) (F n)) := by
  refine ⟨h₀,?_⟩
  intro i hi
  obtain ⟨hg,hrest⟩ := h.2 i hi
  refine ⟨?_,hrest⟩
  by_cases he : i = 0
  · subst i
    exact first_gap (by positivity) hp (F 0) h.1
  · exact gaps_of_link (by positivity) (F i) (hg (Nat.pos_of_ne_zero he))

/-- The nominal scalar identity, joint continuity of the initial
link, and continuity of the two rate functions remove all the
smallness and rate hypotheses from ClockBounds. -/
theorem clock_bounds_of_links {p : Rect s} {C : Mixed.Frame (Mixed.nominal a p)}
    {c : Mixed.Verified a p C} (hs : s ≤ 1/32)
    (z : ClockSeed a p) (P Q : Global.Diff → ℝ) (F : Global.Diff → ℝ → ℝ)
    (hP : P (Mixed.nominal a p) = s^4) (hQ : Q (Mixed.nominal a p) = s^4)
    (hcP : ContinuousAt P (Mixed.nominal a p)) (hcQ : ContinuousAt Q (Mixed.nominal a p))
    (hn : ∀ y ∈ Tuning.intervals (s^4),
      F (Mixed.nominal a p) y = y + firstDisplacement (s^4) p.val y)
    (hc : ∀ y ∈ Tuning.intervals (s^4),
      ContinuousAt (fun v : Global.Diff × ℝ => F v.1 v.2) (Mixed.nominal a p,y))
    (h : ∀ᶠ g : Global.Diff in 𝓝 (Mixed.nominal a p),
      ∀ x ∈ (a.member p).regions.O, ∀ vs,
        OrbitList (g : Global.M → Global.M) (a.member p).regions x vs →
        ∃ (u : Filtration.Readings Global.M) (L : ℕ → ℝ → ℝ), L 0 = F g ∧
          LinkBounds d t A s (c.recentered.seed (s^4) z.β z.θ z.ratio g)
            (g : Global.M → Global.M) (a.member p).regions x vs u (P g) (Q g) L) :
    ClockBounds a p t A c := by
  refine ⟨z,?_⟩
  have hp := a.scale.pos
  filter_upwards [h,rate_near hp hP hcP,rate_near hp hQ hcQ,
    initial_perturbed hp hs p F hn hc] with g hg h₁ h₂ h₀ x hx vs hv
  obtain ⟨u,L,he,hl⟩ := hg x hx vs hv
  rw [← he] at h₀
  exact ⟨P g,Q g,u,_,h₁.1,h₂.1,h₁.2,h₂.2,orbit_estimates_of_links hp h₁.1 h₀ hl⟩

#print axioms orbit_estimates_of_links
#print axioms clock_bounds_of_links
end Links

end Closing.Fold
