module

public import Lean
public import Lean.CoreM
public import Lean.Replay

@[expose] public section
/-!
A single-pass driver for Lean.Kernel.Environment.replay. This file is a
standalone command, outside the mathematical import graph. The initial
kernel environment imports only external dependencies. Project modules
are replayed from their object files in dependency order. The last object part includes private declarations.
-/
open Lean

def project (n : Name) : Bool :=
  [`Solution, `JournalV3, `checks.C2StatementAudit, `Adapt, `AnalyticRigidity, `Assemble, `Block, `Bridge, `CircleRigidity, `CircleTests, `ClockTests, `ClosingVerification, `Conic, `Construction, `ContactDegree, `ContactRows, `ContactShape, `DigitSeparation, `Eliminate, `Entries, `Euler, `ExplicitOval, `Family, `FamilyRanks, `Fibers, `Full, `Generic, `GenericCount, `GenericDescent, `GenericProjection, `Ground, `Kernel, `MovingLift, `MovingMatch, `NomRows, `Nominal, `NominalSwitch, `ObsWeights, `Origin, `OvalAlgebra, `OvalConverse, `OvalGraph, `OvalNeighborhood, `OvalProperties, `OvalUniform, `ParameterChoice, `Parameters, `PoleRemoval, `RealBridge, `RealBuild, `RealContacts, `RealData, `RealDescent, `RealDirections, `RealPolar, `RealSignal, `RecoverBase, `RecoverLift, `Reduced, `Represent, `Retain, `Section10Clock, `Section10Coefficients, `Section10Direction, `Section10Modes, `Section10Projection, `Section10Rank, `SectionTen, `SepFamily, `Separate, `ShiftLift, `SlopeBounds, `SmoothParams, `SmoothSys, `SolveInitial, `SpecialCheck, `Starting, `System, `Transfer, `TupleRank, `ZeroContacts].any (·.isPrefixOf n)

def journalDependencies (env : Lean.Kernel.Environment) : IO Unit := do
  let mut todo := [`JournalV3.theorem_1_1_and_corollary_1_2]
  let mut seen : NameSet := ∅
  let mut axioms : NameSet := ∅
  while !todo.isEmpty do
    let n := todo.head!
    todo := todo.tail!
    if seen.contains n then continue
    seen := seen.insert n
    let some ci := env.find? n | throw <| IO.userError s!"Unknown declaration {n}"
    if let .axiomInfo _ := ci then axioms := axioms.insert n
    for d in ci.getUsedConstantsAsSet do
      if !seen.contains d then todo := d :: todo
    if let .inductInfo i := ci then todo := i.ctors ++ todo
  for n in [`Closing.Analytic.corollary_1_2_strengthened,
      `Closing.Analytic.corollary_1_2, `Closing.Charts.closing_in_charts,
      `Closing.Fold.Exponent.physical_exists, `Closing.FiniteVisits.ergodic_windows] do
    if seen.contains n then throw <| IO.userError s!"Unexpected use of {n}"
  for n in [`Closing.Analytic.with_plan, `JournalV3.lemma_6_2,
      `JournalV3.visit_density, `JournalV3.proposition_6_6, `Closing.Charts.radial_eq_atlas,
      `Closing.Charts.approximable_iff, `C2.Transfer.section_ten, `Closing.Window.no_deep_failure, `JournalV3.supported_ergodic,
      `Closing.Fold.Exponent.lemma_6_2_segments, `Closing.Fold.Exponent.lemma_6_2,
      `Closing.MET.oseledets, `Closing.Fold.Exponent.TangentRegular.intrinsic,
      `Closing.MET.level_dim, `Closing.MET.level_limits,
      `Closing.Fold.Exponent.RegularSpectrum.counts] do
    unless seen.contains n do throw <| IO.userError s!"Missing dependency {n}"
  for n in axioms.toList do
    unless [`propext,`Classical.choice,`Quot.sound].contains n do throw <| IO.userError s!"Additional axiom {n}"
  IO.println s!"Verified the joint proof through Lemma 6.2 and Proposition 6.6. Axioms {axioms.toList}"


def independentDependencies (env : Lean.Kernel.Environment) : IO Unit := do
  let mut todo := [`StatementAudit.via_lemma_6_2]
  let mut seen : NameSet := ∅
  let mut axioms : NameSet := ∅
  while !todo.isEmpty do
    let n := todo.head!
    todo := todo.tail!
    if seen.contains n then continue
    seen := seen.insert n
    let some ci := env.find? n | throw <| IO.userError s!"Unknown declaration {n}"
    if let .axiomInfo _ := ci then axioms := axioms.insert n
    for d in ci.getUsedConstantsAsSet do
      if !seen.contains d then todo := d :: todo
    if let .inductInfo i := ci then todo := i.ctors ++ todo
  for n in [`Closing.Analytic.corollary_1_2_strengthened,
      `Closing.Analytic.corollary_1_2, `StatementAudit.corollary_1_2,
      `Closing.Fold.Exponent.physical_exists, `Closing.FiniteVisits.ergodic_windows] do
    if seen.contains n then throw <| IO.userError s!"Unexpected use of {n}"
  for n in [`Closing.Analytic.with_plan, `StatementAudit.apply_to_limit,
      `StatementAudit.mass_from_marks, `StatementAudit.supported_ergodic,
      `Closing.Fold.Exponent.lemma_6_2_segments, `Closing.Fold.Exponent.lemma_6_2,
      `Closing.MET.oseledets, `Closing.Fold.Exponent.TangentRegular.intrinsic,
      `Closing.MET.level_dim, `Closing.MET.level_limits,
      `Closing.Fold.Exponent.RegularSpectrum.counts] do
    unless seen.contains n do throw <| IO.userError s!"Missing dependency {n}"
  for n in axioms.toList do
    unless [`propext,`Classical.choice,`Quot.sound].contains n do throw <| IO.userError s!"Additional axiom {n}"
  IO.println s!"Verified the separate proof through Lemma 6.2. Axioms {axioms.toList}"


def earlierDependencies (env : Lean.Kernel.Environment) : IO Unit := do
  for root in [`Closing.Charts.regular_iff_contMDiff, `Closing.Charts.radial_eq_atlas,
      `Closing.Charts.tendsto_iff_uniform_on_compacts, `Closing.Charts.chartHomeomorph,
      `Closing.Charts.closing_in_charts,
      `Closing.MET.oseledets, `Closing.Fold.Exponent.derivative_oseledets,
      `Closing.Analytic.theorem_1_1_explicit, `Closing.Analytic.corollary_1_2,
      `Closing.Fold.Exponent.lemma_6_2, `Closing.Fold.Exponent.lemma_6_2_segments,
      `Closing.Analytic.corollary_1_2_strengthened] do
    let mut todo := [root]
    let mut visited : NameSet := ∅
    let mut axs : NameSet := ∅
    while !todo.isEmpty do
      let name := todo.head!
      todo := todo.tail!
      if visited.contains name then continue
      visited := visited.insert name
      let some ci := env.find? name | throw <| IO.userError s!"Missing {name}"
      if let .axiomInfo _ := ci then axs := axs.insert name
      for dep in ci.getUsedConstantsAsSet do
        if !visited.contains dep then todo := dep :: todo
      if let .inductInfo i := ci then todo := i.ctors ++ todo
    for name in [`Closing.Short.angular, `Closing.Short.pencil_test, `Closing.Cert.modular_nonzero,
        `Closing.theorem_1_1, `Closing.Short.theorem_1_1, `Closing.proposition_2_2,
        `Closing.Angular.System.minor, `Closing.Cert.construct] do
      if visited.contains name then throw <| IO.userError s!"Unexpected dependency {name}"
    for name in axs.toList do
      unless [`propext,`Classical.choice,`Quot.sound].contains name do
        throw <| IO.userError s!"Unexpected axiom {name}"
    let required := 
        [`C2.Transfer.generic_compatibility,`Closing.Analytic.Pencil.separated,
         `Closing.Analytic.Polar.concrete_kernel_infinite,`Closing.Analytic.Polar.concrete_kernel_finite,
         `C2.Compatibility.Special.compatibility,`C2.Transfer.spec_kernel,`C2.Compatibility.Special.normalized,
         `C2.Transfer.section_ten, `C2.Transfer.Nominal.switch_of_geometric, `C2.Transfer.Nominal.persists,
         `C2.Transfer.Nominal.choose_parameters, `Starting.Geometric.moving_if, `Closing.ExplicitOval.properties_near,
         `Closing.Analytic.Digits.lemma_2_1, `Closing.Analytic.construction, `Closing.Analytic.marked_from_switch,
         `Closing.Window.no_deep_failure,`Closing.Fold.Family.CellSystem.segments,
        `Closing.FiniteVisits.recurrence,`Closing.Angular.System.detect_analytic]
    let extra := if root == `Closing.Analytic.theorem_1_1_explicit then
        [`Closing.Analytic.from_switch, `Closing.Analytic.theorem_1_1]
      else
        [`Closing.FiniteVisits.invariant, `Closing.Mane.ergodic_max,
         `Closing.Mane.ae_not_approximable, `Closing.Mane.approaches_iterate]
    let met :=
        [`Closing.MET.ergodic_average, `Closing.MET.ergodic_extension, `Closing.MET.project_ae,
         `Closing.MET.ergodic_lift, `Closing.MET.frame_extension, `Closing.MET.diagonal,
         `Closing.MET.scalar, `Closing.MET.columns, `Closing.MET.orbit_frames,
         `Closing.MET.max_rate, `Closing.MET.pull_basis, `Closing.MET.oseledets]
    let tangent := met ++
        [`Closing.MET.dim_tangent, `Closing.MET.deriv_cont, `Closing.MET.deriv_inj,
         `Closing.MET.deriv_map, `Closing.Fold.Exponent.derivative_oseledets]
    let derivative := tangent ++
        [`Closing.Fold.Exponent.chart_orbit, `Closing.Fold.Exponent.TangentRegular.in_chart,
         `Closing.Fold.Exponent.TangentRegular.intrinsic,
         `Closing.MET.level_dim, `Closing.MET.level_limits, `Closing.Fold.Exponent.LyapunovSpectrum.spaces,
         `Closing.Fold.Exponent.spectrum_of_growth] ++
        [`Closing.Fold.Exponent.gap_control, `Closing.Fold.Exponent.run_data,
         `Closing.Fold.Exponent.link_deriv, `Closing.Fold.Exponent.neutral_seed,
         `Closing.Fold.Exponent.TreeTest.full, `Closing.Fold.Exponent.subexponential,
         `Closing.Fold.Exponent.Central.ambient_unique, `Closing.Fold.Exponent.Central.index,
         `Closing.Fold.Exponent.Signature.shift, `Closing.Fold.Exponent.RegularSpectrum.counts,
         `Closing.Fold.Exponent.ergodic_nonlacunary_both, `Closing.Fold.Exponent.to_all_times,
         `Closing.Fold.Exponent.all_marks, `Closing.Fold.Exponent.actual_marked,
         `Closing.Fold.Exponent.between, `Closing.Fold.Exponent.stable_plane,
         `Closing.Fold.Exponent.contracts_shift, `Closing.Fold.Exponent.forward_filtration]
    let regularity := [`Closing.Charts.regularAt_iff_contMDiffAt,
        `Closing.Charts.embed_contMDiff, `Closing.Charts.retract_contMDiffAt]
    let coordinates := [`Closing.Charts.standard_cover, `Closing.Charts.stereo_cover,
        `Closing.Charts.continuous_tests_iff, `Closing.Charts.continuous_topologyOf_iff,
        `Closing.Charts.RadialFamily.inCharts, `Closing.Charts.InCharts.joint_radial,
        `Closing.Charts.InCharts.radialFamily, `Closing.Charts.inverse_values,
        `Closing.Charts.joint_inverse, `Closing.Charts.inverse_inCharts,
        `Closing.Charts.continuous_uniform_of_joint, `Closing.Charts.radial_eq_of_cover]
    let atlas := coordinates ++ [`Closing.Charts.stereo_atlas,
        `Closing.Charts.chart_eq_atlas, `Closing.Charts.radial_eq_atlas]
    let intrinsic := regularity ++ atlas ++ [`Closing.Charts.bundle,
        `Closing.Charts.bundle_continuous, `Closing.Charts.bundle_symm_continuous]
    let tests := if root == `Closing.Charts.regular_iff_contMDiff then regularity
      else if root == `Closing.Charts.radial_eq_atlas then atlas
      else if root == `Closing.Charts.tendsto_iff_uniform_on_compacts then
        coordinates ++ [`Closing.Charts.stereo_atlas, `Closing.Charts.tendsto_tests_iff]
      else if root == `Closing.Charts.chartHomeomorph then intrinsic
      else if root == `Closing.Charts.closing_in_charts then
        intrinsic ++ derivative ++ [`Closing.Charts.approximable_iff,
          `Closing.Charts.smooth_iff_contMDiff, `Closing.Analytic.corollary_1_2_strengthened]
      else if root == `Closing.MET.oseledets then met
      else if root == `Closing.Fold.Exponent.derivative_oseledets then tangent
      else if root == `Closing.Fold.Exponent.lemma_6_2_segments then
        derivative ++ [`Closing.Fold.Exponent.lemma_6_2, `Closing.Unfold.returnTime_top,
          `Closing.FiniteVisits.support_aux, `Closing.Fold.Exponent.weak_physical_ae]
      else if root == `Closing.Fold.Exponent.lemma_6_2 then
        derivative ++ [`Closing.FiniteVisits.support_aux, `Closing.Fold.Exponent.weak_physical_ae]
      else if root == `Closing.Analytic.corollary_1_2_strengthened then
        (required.erase `Closing.Analytic.marked_from_switch) ++ extra ++ derivative ++
         [`Closing.Analytic.with_plan, `Closing.Fold.Exponent.physical_exists,
          `Closing.FiniteVisits.ergodic_windows]
      else required ++ extra
    for name in tests do
      unless visited.contains name do throw <| IO.userError s!"Missing dependency {name}"
    for name in [`propext,`Classical.choice,`Quot.sound] do
      unless axs.contains name do throw <| IO.userError s!"Did not find expected axiom {name}"
    IO.println s!"{root} visited {visited.toList.length} declarations. Axioms {axs.toList}"


/-- Inspect the complete logical closure of each compared theorem after replay. -/
def checkClaims (env : Lean.Kernel.Environment) : IO Unit := do
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  for (root, implementation) in
      [(`ClosingClaim.theorem_1_1, `JournalV3.theorem_1_1),
       (`ClosingClaim.theorem_1_1_and_corollary_1_2, `JournalV3.theorem_1_1_and_corollary_1_2)] do
    let mut todo := [root]
    let mut seen : NameSet := ∅
    let mut used : NameSet := ∅
    while !todo.isEmpty do
      let name := todo.head!
      todo := todo.tail!
      if seen.contains name then continue
      seen := seen.insert name
      let some ci := env.find? name | throw <| IO.userError s!"Missing {name}"
      if let .axiomInfo _ := ci then
        unless allowed.contains name do throw <| IO.userError s!"Unexpected axiom {name}"
        used := used.insert name
      for dep in ci.getUsedConstantsAsSet do
        if !seen.contains dep then todo := dep :: todo
      if let .inductInfo i := ci then todo := i.ctors ++ todo
    unless seen.contains implementation do throw <| IO.userError s!"Missing {implementation}"
    for n in allowed do
      unless used.contains n do throw <| IO.userError s!"Missing expected axiom {n}"
    IO.println s!"{root} reached {implementation} in {seen.toList.length} declarations. Axioms {used.toList}"

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  if args.isEmpty then throw <| IO.userError "Missing project modules"
  let mut ext : Array Import := #[]
  let mut seen : NameSet := ∅
  let mut data : Array (Name × ModuleData) := #[]
  for arg in args do
    let n := arg.toName
    unless project n && !seen.contains n do throw <| IO.userError s!"Unexpected {n}"
    let file ← findOLean n
    let mut fs := #[file]
    let s := OLeanLevel.server.adjustFileName file
    if ← s.pathExists then
      fs := fs.push s
      let p := OLeanLevel.private.adjustFileName file
      if ← p.pathExists then fs := fs.push p
    let parts ← readModuleDataParts fs
    let some (m, _) := parts.back? | throw <| IO.userError s!"Missing object data for {n}"
    for i in m.imports do
      if project i.module then
        unless seen.contains i.module do
          throw <| IO.userError s!"Missing earlier dependency {i.module} for {n}"
      else if !seen.contains i.module then
        seen := seen.insert i.module
        ext := ext.push {module := i.module}
    seen := seen.insert n
    data := data.push (n,m)
  IO.println s!"Preparing {data.size} modules using {ext.size} direct external imports"
  let env ← importModules ext {}
  for n in env.header.moduleNames do
    if project n then throw <| IO.userError s!"Unexpected initial project dependency {n}"
  let mut k := env.toKernelEnv
  let mut checked := 0
  let mut todo : List Name := []
  let mut executable := 0
  for (n,m) in data do
    let mut decls : Std.HashMap Name ConstantInfo := {}
    unless m.constNames.size == m.constants.size do
      throw <| IO.userError s!"Incomplete declaration data for {n}"
    for name in m.constNames, ci in m.constants do
      if ci.isUnsafe || ci.isPartial then
        IO.println s!"Compiler implementation outside the logical kernel: {name}"
        executable := executable + 1
        continue
      if let .axiomInfo _ := ci then throw <| IO.userError s!"Project axiom {name}"
      todo := name :: todo
      decls := decls.insert name ci
    IO.println s!"replaying {n} ({decls.size} declarations)"
    (← IO.getStdout).flush
    k ← k.replay decls
    checked := checked + decls.size
  -- Inspect the entire dependency closure, including declarations that have
  -- no named axiom-report command. Use the replayed kernel environment.
  let mut visited : NameSet := ∅
  let mut axioms : NameSet := ∅
  let mut count := 0
  while !todo.isEmpty do
    let name := todo.head!
    todo := todo.tail!
    if visited.contains name then continue
    visited := visited.insert name
    count := count + 1
    let some ci := k.find? name | throw <| IO.userError s!"Missing dependency {name}"
    if let .axiomInfo _ := ci then
      axioms := axioms.insert name
      unless [`propext, `Classical.choice, `Quot.sound].contains name do
        throw <| IO.userError s!"Additional axiom {name}"
    for dep in ci.getUsedConstantsAsSet do
      if !visited.contains dep then todo := dep :: todo
    if let .inductInfo i := ci then
      todo := i.ctors ++ todo
  IO.println s!"Scanned {count} declarations including transitive external dependencies."
  IO.println s!"Axioms in the dependency closure: {axioms.toList}"
  IO.println s!"Kernel replay passed for {data.size} modules and {checked} logical declarations."
  IO.println s!"{executable} nonlogical implementations excluded by Lean replay."


  checkClaims k
  journalDependencies k
  independentDependencies k
  earlierDependencies k
  IO.println "All dependency checks passed."
