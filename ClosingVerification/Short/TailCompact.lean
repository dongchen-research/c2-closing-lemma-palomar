module

public import ClosingVerification.Short.InfiniteTail
public import ClosingVerification.WindowUniform

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [des : Closing.Design]

/-! Compactness on an infinite product of bounded one-level records. Each
fixed pair of consecutive levels is required only eventually. -/
noncomputable section
namespace Closing.Window
set_option maxHeartbeats 450000
open DigitsReal Rotation Phase Filter Topology Set
local instance : Fact (0 < (1:ℝ)) := ⟨one_pos⟩
variable {M J : Type} [NormedAddCommGroup M] [NormedSpace ℝ M]
    [NormedAddCommGroup J] [NormedSpace ℝ J]
    [FiniteDimensional ℝ M] [FiniteDimensional ℝ J]
variable {F : Variation M J} {b θ C B : ℝ}

/-- No sequence of first failures can have arbitrarily many preceding
levels while its scale goes to zero and its rates approach the nominal
rates. Unused records can be filled by a copy of the first record. -/
theorem no_tail_sequence
    (hd : Detect F.A) (hb : 0 < b) (h1 : b < 1) (hθ : Irrational θ)
    (p : ℕ → Rates) (f : ℕ → Tape M J) (hp : Tendsto p atTop (𝓝 (0,b,θ)))
    (hbox : ∀ n i, f n i ∈ box B)
    (hfail : ∀ᶠ n in atTop, 1 ≤ mass (f n 0))
    (hstep : ∀ i, ∀ᶠ n in atTop, Prior C (p n) (f n (i+1)) (f n i))
    (hproj : ∀ i, ∀ᶠ n in atTop, Projected F C (p n).1 (f n (i+2)) (f n (i+1))) :
    False := by
  let K : Set (Tape M J) := Set.pi univ fun _ => box B
  have hk : IsCompact K := isCompact_univ_pi (fun _ => box_compact B)
  obtain ⟨g,_,φ,hφ,hg⟩ := hk.tendsto_subseq (x := f) (fun n i _ => hbox n i)
  have hp' := hp.comp hφ.tendsto_atTop
  have hall (l : ℕ) : Bad F l C (0,b,θ) g := by
    have hpairs : Tendsto (fun n => (p (φ n), f (φ n))) atTop (𝓝 ((0,b,θ),g)) :=
      hp'.prodMk_nhds hg
    apply (bad_closed l C F).mem_of_tendsto hpairs
    have hs : ∀ᶠ n in atTop, ∀ i < l+2, Prior C (p n) (f n (i+1)) (f n i) :=
      (eventually_all_finite (finite_Iio (l+2))).mpr fun i _ => hstep i
    have hq : ∀ᶠ n in atTop, ∀ i ≤ l, Projected F C (p n).1 (f n (i+2)) (f n (i+1)) :=
      (eventually_all_finite (finite_Iic l)).mpr fun i _ => hproj i
    exact hφ.tendsto_atTop.eventually (show ∀ᶠ n in atTop, Bad F l C (p n) (f n) from
      hfail.and (hs.and hq))
  have hs (i : ℕ) := (hall i).2.1 i (by omega)
  have hq (i : ℕ) := (hall i).2.2 i le_rfl
  have hge := (hall 0).1
  obtain ⟨hj,hu,hv⟩ := tail_vanishes hd hb h1 hθ hs hq 0
  simp [mass,hj,hu,hv] at hge
  linarith

/-- Failure tapes with the stated bounds cannot exist at depths tending to infinity. -/
theorem no_deep_failure
    (hd : Detect F.A) (hb : 0 < b) (h1 : b < 1) (hθ : Irrational θ)
    (p : ℕ → Rates) (f : ℕ → Tape M J) (d : ℕ → ℕ)
    (hp : Tendsto p atTop (𝓝 (0,b,θ))) (hdepth : Tendsto d atTop atTop)
    (hbox : ∀ n i, i ≤ d n+2 → f n i ∈ box B)
    (hbad : ∀ n, Bad F (d n) C (p n) (f n)) : False := by
  let g := fun n i => f n (min i (d n+2))
  refine no_tail_sequence (C:=C) (B:=B) hd hb h1 hθ p g hp
    (fun n i => hbox n _ (min_le_right _ _)) ?_ ?_ ?_
  · exact Eventually.of_forall fun n => by simpa [g] using (hbad n).1
  · intro i
    filter_upwards [hdepth.eventually (eventually_ge_atTop i)] with n hn
    simp only [g,min_eq_left (show i+1 ≤ d n+2 by omega),min_eq_left (show i ≤ d n+2 by omega)]
    exact (hbad n).2.1 i (by omega)
  · intro i
    filter_upwards [hdepth.eventually (eventually_ge_atTop i)] with n hn
    simp only [g,min_eq_left (show i+2 ≤ d n+2 by omega),min_eq_left (show i+1 ≤ d n+2 by omega)]
    exact (hbad n).2.2 i hn

#print axioms no_tail_sequence
#print axioms no_deep_failure
end Closing.Window
