module

public import ClosingVerification.METSpaces
public import ClosingVerification.ExponentFiltration
public import ClosingVerification.ExponentStable
public import ClosingVerification.ExponentBetween
public import ClosingVerification.ExponentShift
public import ClosingVerification.ExponentRegular
public import ClosingVerification.ExponentConstruction

@[expose] public section
/-! Lemma 6.2 and Corollary 1.2. The orbitwise statement uses actual
derivatives in both time directions, on all iterates. A single spectrum with
multiplicities is obtained before quantifying over almost every point. -/
noncomputable section
open Set Topology Filter
namespace Closing.Fold.Exponent
open Local Local.Escape Global Angular Nominal LinkRound Unfold
set_option maxHeartbeats 2400000
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
set_option backward.isDefEq.respectTransparency false
variable [des : Closing.Design] [fig : Closing.OvalData]
variable {Δ b R s σ l δ : ℝ} {K : Set Concrete.V} {d : Switch.Data Δ}
  {m : Family d b R s σ l δ K} {p : Rect s}
  (u : Rows.Plan m) (hp : u.InBox p) (hb : SwitchBound d R)

open MeasureTheory
open scoped Closing.Mane ENNReal

/-- At a point reaching a mark after j iterates, use the smooth chart
obtained by pulling the mark chart back j iterates by the diffeomorphism. -/
def GrowthFlag (g : Global.Diff) (x : M) : Prop :=
  ∃ (r : Rates) (ρ t : ℝ) (j : ℕ) (z : Ends), 0 < ρ ∧ 0 < t ∧
    let e := (reverseDiff g)^[j] ∘ encode r ρ t
    e z = x ∧ Signature e g z ∧ ForwardFlag (lengths e g z)

/-- The same list applies to tangent vectors and to the chart used for the growth estimates. -/
def AdaptedSpectrum (g : Global.Diff) (x : M) (χ : Fin 28 → ℝ) : Prop :=
  TangentRegular g x χ ∧ LyapunovSpectrum g x χ ∧
  ∃ (r : Rates) (ρ t : ℝ) (j : ℕ) (z : Ends), 0 < ρ ∧ 0 < t ∧
    let e := (reverseDiff g)^[j] ∘ encode r ρ t
    e z = x ∧ Signature e g z ∧ ForwardFlag (lengths e g z) ∧
    RegularSpectrum (lengths e g z) (lengths e (reverseDiff g) z) χ

/-- Each multiplicity agrees with the dimension of the corresponding
two-sided Lyapunov space. In particular the space of exponent 0 has dimension 1. -/
def SignedSpectrum (g : Global.Diff) (x : M) (χ : Fin 28 → ℝ) : Prop :=
  AdaptedSpectrum g x χ ∧ LyapunovSpaces g x χ

include des fig in
theorem spectrum_of_growth {g : Global.Diff} {ν : ProbabilityMeasure M}
    (hν : Ergodic (g : M → M) (ν : Measure M))
    (hg : ∀ᵐ x ∂(ν : Measure M), GrowthFlag g x) :
    ∃ χ : Fin 28 → ℝ, SpectrumCounts χ ∧
      ∀ᵐ x ∂(ν : Measure M), SignedSpectrum g x χ := by
  obtain ⟨χ,hχ⟩ := derivative_oseledets g ν hν
  have hr : ∀ᵐ x ∂(ν : Measure M), AdaptedSpectrum g x χ := by
    filter_upwards [hχ,hg] with x hx hy
    obtain ⟨r,ρ,t,j,z,hρ,ht,he,hs,hf⟩ := hy
    exact ⟨hx,hx.intrinsic,r,ρ,t,j,z,hρ,ht,he,hs,hf,hx.in_chart (r := r) hρ ht j z he⟩
  obtain ⟨x,_,_,r,ρ,t,j,z,_,_,_,⟨hf,hb,v,hv,hz⟩,_,hreg⟩ := hr.exists
  have hc := hreg.counts hf hb hv hz
  exact ⟨χ,hc,hr.mono fun _ hx => ⟨hx,hx.2.1.spaces hc⟩⟩

theorem shifted_spectrum {r : Rates} {ρ t : ℝ} {g : Global.Diff}
    {x : M} {j : ℕ} {z : Ends} (hρ : 0 < ρ) (ht : 0 < t)
    (he : encode r ρ t z = g^[j] x)
    (h : Signature (encode r ρ t) g z)
    {S : Submodule ℝ Ends} (hd : Module.finrank ℝ S = 13)
    (hs : ContractsOn (lengths ((reverseDiff g)^[j] ∘ encode r ρ t) g z) S) :
    GrowthFlag g x := by
  have hn := h.shift hρ.ne' ht.ne' j
  exact ⟨r,ρ,t,j,z,hρ,ht,reverse_iterate (g := g) he.symm,hn,forward_filtration hn hd hs⟩

theorem from_visits (p : Rect s) {ν : ProbabilityMeasure M}
    (hν : Ergodic ((m.member p).stage.map : M → M) (ν : Measure M))
    {A : Set M} (ha : MeasurableSet A) (hsub : A ⊆ (m.member p).regions.O)
    (hm : 0 < (ν : Measure M) A)
    (hv : ∀ᵐ x ∂(ν : Measure M), x ∈ A →
      actual (m.member p).stage.map.homeo (m.member p).regions.O x ∈ taggedSet u p) :
    ∀ᵐ x ∂(ν : Measure M), GrowthFlag (m.member p).stage.map x := by
  let g := (m.member p).stage.map
  let O := (m.member p).regions.O
  have ho : 0 < (ν : Measure M) O := hm.trans_le (measure_mono hsub)
  have ht : ∀ᵐ x ∂(ν : Measure M), Nonlacunary (fun n => g^[n] x ∈ O) ∧
      Nonlacunary (fun n => g.homeo.symm^[n] x ∈ O) :=
    ergodic_nonlacunary_both (e := g.homeo.toMeasurableEquiv) hν (m.member p).openSet.measurableSet ho
  have hu := ae_all_iff.mpr (fun n : ℕ =>
    (hν.toMeasurePreserving.iterate n).quasiMeasurePreserving.ae (hv.and (ht.and (ergodic_nonlacunary hν ha hm))))
  filter_upwards [ergodic_nonlacunary hν ha hm,hu] with x hx h
  obtain ⟨j,hj⟩ := hx.frequent.exists
  obtain ⟨hv,⟨hf,hr⟩,ha'⟩ := h j
  obtain ⟨z,hz,hs⟩ := marked_signature u (p := p) (hv hj) hf hr
  have he (i : ℕ) : g^[i] (g^[j] x) ∈ A →
      actual g.homeo O (g^[i] (g^[j] x)) ∈ taggedSet u p := by
    rw [← Function.iterate_add_apply]
    exact (h (i+j)).1
  obtain ⟨y,hy,hk,honto,hback,hpair⟩ := between u p hsub hj he
  have hid : z = y :=
    (show Function.LeftInverse (decode m.r (s^4) u.t) (readAt u) from
      decode_encode (pow_pos m.scale.pos 4).ne' u.tpos.ne').injective (hz.trans hy.symm)
  subst y
  obtain ⟨S,hS,hc⟩ := stable_plane ha'.frequent honto hback hpair
  have hct := contracts_shift (g := g) (r := m.r) (z := z)
    (pow_pos m.scale.pos 4).ne' u.tpos.ne' compact_unit ha' hk hc j
  exact shifted_spectrum (g := g) (j := j) (pow_pos m.scale.pos 4) u.tpos hz hs hS hct


include hb in
/-- Every empirical accumulation point of increasingly long block
prefixes has this property for every ergodic probability on its
support giving positive mass to the mark neighborhood. -/
theorem lemma_6_2 {N k : ℕ → ℕ} (j : ℕ → Fin 4)
    (z : ∀ n, Domain (RoundBox.box (s^4)) (j n))
    (ht : Tendsto N atTop atTop) (hbnd : ∀ n, N n ≤ span (k n) + 1)
    {μ ν : ProbabilityMeasure M}
    (hμ : MapClusterPt μ atTop (fun n =>
      (empiricalMeasure ((m.member p).stage.map : M → M)
        (readAt u (point u hp (k n) (j n) (z n))) (N n - 1)).toProbabilityMeasure))
    (hν : Ergodic ((m.member p).stage.map : M → M) (ν : Measure M))
    (hs : (ν : Measure M).support ⊆ (μ : Measure M).support)
    (hm : 0 < (ν : Measure M) (m.member p).regions.O) :
    ∃ χ : Fin 28 → ℝ, SpectrumCounts χ ∧
      ∀ᵐ x ∂(ν : Measure M), SignedSpectrum (m.member p).stage.map x χ := by
  apply spectrum_of_growth hν
  apply from_visits u p hν (m.member p).openSet.measurableSet Subset.rfl hm
  filter_upwards [weak_physical_ae u hp hb j z ht hbnd hμ hν hs] with x hx ho
  obtain ⟨v,hv,_⟩ := (hx ho).2.2.1
  exact ⟨v,hv⟩

include hp hb in
/-- The orbit segment in Section 6 starts at level n+2 (index n+1) in a block of type 1.
The empirical measure includes time 0 and omits time returnTime n.
The compact set of marks may be any subset of O of positive mass. -/
theorem lemma_6_2_segments
    (z : ℕ → Domain (RoundBox.box (s^4)) 1)
    {μ ν : ProbabilityMeasure M}
    (hμ : MapClusterPt μ atTop (fun n =>
      (empiricalMeasure ((m.member p).stage.map : M → M)
        (readAt u (point u hp (n+1) 1 (z n))) (returnTime n - 1)).toProbabilityMeasure))
    (hν : Ergodic ((m.member p).stage.map : M → M) (ν : Measure M))
    (hs : (ν : Measure M).support ⊆ (μ : Measure M).support)
    {𝒦 : Set M} (hK : 𝒦 ⊆ (m.member p).regions.O) (hm : 0 < (ν : Measure M) 𝒦) :
    ∃ χ : Fin 28 → ℝ, SpectrumCounts χ ∧
      ∀ᵐ x ∂(ν : Measure M), SignedSpectrum (m.member p).stage.map x χ := by
  exact lemma_6_2 u hp hb (N := returnTime) (k := fun n => n + 1)
    (fun _ => 1) z returnTime_top (fun n => by rw [span,returnTime]; omega)
    hμ hν hs (hm.trans_le (measure_mono hK))

include hp hb in
theorem signed_measure :
    ∃ ν : ProbabilityMeasure M, Ergodic ((m.member p).stage.map : M → M) (ν : Measure M) ∧
      ENNReal.ofReal (3/14) ≤ (ν : Measure M) (m.member p).regions.O ∧
      ∃ χ : Fin 28 → ℝ, SpectrumCounts χ ∧
        ∀ᵐ x ∂(ν : Measure M), SignedSpectrum (m.member p).stage.map x χ := by
  obtain ⟨ν,hν,A,ha,ho,hm,h⟩ := physical_exists u hp hb
  have hpos := (ENNReal.ofReal_pos.mpr (by norm_num : (0 : ℝ) < 3/14)).trans_le hm
  exact ⟨ν,hν,hm.trans (measure_mono ho),
    spectrum_of_growth hν (from_visits u p hν ha.measurableSet ho hpos (Eventually.of_forall h))⟩

#print axioms lemma_6_2
#print axioms lemma_6_2_segments
end Closing.Fold.Exponent

namespace Closing.Analytic
open Global MeasureTheory Fold.Exponent
open scoped Closing.Mane ENNReal

/-- Corollary 1.2, with a simultaneous conclusion for the same
diffeomorphism and the same ergodic probability. -/
theorem corollary_1_2_strengthened :
    ∃ (f : Diff) (x : M) (O : Set M) (V : Set Diff) (ν : ProbabilityMeasure M) (χ : Fin 28 → ℝ),
    Smooth f ∧ Recurrent f x ∧ IsOpen O ∧ x ∈ O ∧
      IsOpen V ∧ f ∈ V ∧ (∀ g ∈ V, Excludes O g) ∧
      Ergodic (f : M → M) (ν : Measure M) ∧
      ENNReal.ofReal (3/14) ≤ (ν : Measure M) O ∧
      SpectrumCounts χ ∧
      ∀ᵐ y ∂(ν : Measure M), ¬ Mane.Approximable f y ∧ SignedSpectrum f y χ := by
  let P (f : Diff) (O : Set M) := ∃ ν : ProbabilityMeasure M,
    Ergodic (f : M → M) (ν : Measure M) ∧ ENNReal.ofReal (3/14) ≤ (ν : Measure M) O ∧
      ∃ χ : Fin 28 → ℝ, SpectrumCounts χ ∧
        ∀ᵐ y ∂(ν : Measure M), SignedSpectrum f y χ
  obtain ⟨f,x,O,hf,hx,ho,hxo,hex,ν,hν,hm,χ,hχ,hs⟩ := with_plan (P := P)
    (fun u hp hb => signed_measure u hp hb)
  obtain ⟨V,hv,hopen,hmem⟩ := mem_nhds_iff.mp hex
  have hpos := (ENNReal.ofReal_pos.mpr (by norm_num : (0 : ℝ) < 3/14)).trans_le hm
  exact ⟨f,x,O,V,ν,χ,hf,hx,ho,hxo,hopen,hmem,hv,hν,hm,hχ,
    (Mane.ae_not_approximable hν ho hpos hex).and hs⟩

#print axioms corollary_1_2_strengthened
end Closing.Analytic

