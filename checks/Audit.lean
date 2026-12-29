module

public import ClosingVerification
public import Lean

@[expose] public section
open Lean
#print Closing.Global.Statement
#print Closing.Global.M
#print Closing.Global.Regular
#print Closing.Global.Diff
#print Closing.Global.Smooth
#print Closing.Global.profile
#print Closing.Charts.standardCharts
#print Closing.Charts.overlap
#print Closing.Charts.jet
#print Closing.Charts.localJet
#print Closing.Charts.tests
#print Closing.Charts.atlasTests
#print Closing.Charts.atlasTopology
#print Closing.Charts.intrinsicTopology
#check Closing.Charts.regular_iff_contMDiff
#check Closing.Charts.smooth_iff_contMDiff
#check Closing.Charts.admissible_iff_contMDiff
#check Closing.Charts.radial_eq_of_cover
#check Closing.Charts.radial_eq_atlas
#check Closing.Charts.tendsto_iff_uniform_on_compacts
#check Closing.Charts.chartHomeomorph
#check Closing.Charts.closing_in_charts
#print axioms Closing.Charts.regular_iff_contMDiff
#print axioms Closing.Charts.radial_eq_atlas
#print axioms Closing.Charts.tendsto_iff_uniform_on_compacts
#print axioms Closing.Charts.chartHomeomorph
#print axioms Closing.Charts.closing_in_charts
#print Closing.Global.Recurrent
#print Closing.Global.Excludes
#check Closing.Analytic.theorem_1_1_explicit
#print Closing.Mane.Approximable
#check Closing.Analytic.corollary_1_2
#print axioms Closing.Analytic.corollary_1_2
#print axioms C2.Transfer.section_ten
#print axioms Closing.Analytic.construction
#print axioms Closing.Analytic.theorem_1_1
#print axioms Closing.Analytic.theorem_1_1_explicit
#print Closing.MET.Rate
#print Closing.MET.RegularOrbit
#check Closing.MET.oseledets
#print axioms Closing.MET.oseledets
#print Closing.MET.tangent
#print Closing.MET.deriv
#print Closing.Fold.Exponent.TangentRegular
#print Closing.Fold.Exponent.LyapunovSpectrum
#check Closing.Fold.Exponent.TangentRegular.intrinsic
#check Closing.Fold.Exponent.derivative_oseledets
#print axioms Closing.Fold.Exponent.derivative_oseledets
#print Closing.Fold.Exponent.lengths
#print Closing.Fold.Exponent.ExpandsOn
#print Closing.Fold.Exponent.ExpansionRank
#print Closing.Fold.Exponent.ZeroRate
#print Closing.Fold.Exponent.Signature
#print Closing.Fold.Exponent.Decays
#print Closing.Fold.Exponent.Neutral
#print Closing.Fold.Exponent.Grows
#print Closing.Fold.Exponent.ForwardFlag
#print Closing.Fold.Exponent.RegularRates
#print Closing.Fold.Exponent.RegularSpectrum
#print Closing.Fold.Exponent.SpectrumCounts
#print Closing.Fold.Exponent.GrowthFlag
#print Closing.Fold.Exponent.AdaptedSpectrum
#print Closing.Fold.Exponent.LyapunovSpaces
#check Closing.Fold.Exponent.LyapunovSpectrum.spaces
#print Closing.Fold.Exponent.SignedSpectrum
#check Closing.Fold.Exponent.spectrum_of_growth
#check Closing.Fold.Exponent.lemma_6_2
#check Closing.Fold.Exponent.lemma_6_2_segments
#check Closing.Analytic.corollary_1_2_strengthened
#print axioms Closing.Fold.Exponent.lemma_6_2
#print axioms Closing.Fold.Exponent.lemma_6_2_segments
#print axioms Closing.Analytic.corollary_1_2_strengthened

-- The full dependency traversal runs in checks/Replay.lean after kernel replay.
