# A counterexample to the C² closing lemma

Dong Chen · Indiana University Indianapolis · [Hexagon preprint 2612.11525](https://hexagonmath.org/2612.11525)

This repository contains the Lean proofs of Theorem 1.1 and Corollary 1.2 in the December 29, 2026 manuscript. The two statements selected for comparison are in [Challenge.lean](Challenge.lean). The proofs enter through [Solution.lean](Solution.lean) and [JournalV3.lean](JournalV3.lean). The name JournalV3 comes from the earlier version of the manuscript.

## What to check

**Theorem 1.1.** There exist a smooth diffeomorphism $f$ of $M=S^3\times S^{25}$, a recurrent point $x$, an open neighborhood $O$ of $x$, and a neighborhood $V$ of $f$ in the full $C^2$ diffeomorphism group such that no $g\in V$ has a periodic point in $O$. No restriction is imposed on the support of the perturbation. The Lean statement takes $V$ open, which is equivalent here by shrinking a neighborhood.

**Corollary 1.2.** For the very same $f$ and $O$ one can choose an ergodic invariant Borel probability $\nu$ with $\nu(O)\ge 3/14$. For almost every $y$ there is no sequence of periodic points $p_i$ of maps $g_i$ with $p_i\to y$ and $g_i\to f$ in $C^2$. Counted with multiplicity, there are 13 negative, one zero and 14 positive Lyapunov exponents.

| Comparator declaration | Proof in the development |
| --- | --- |
| `ClosingClaim.theorem_1_1` | `JournalV3.theorem_1_1` |
| `ClosingClaim.theorem_1_1_and_corollary_1_2` | `JournalV3.theorem_1_1_and_corollary_1_2` |

The second statement includes the first so that the map and the open set are bound once. Each proof is an application of the corresponding development theorem by definitional equality. There are no hypotheses about the existence of a construction, any particular saddle configuration, numerical tests or a spectral decomposition.

The Challenge imports Mathlib alone. Its two deliberate `sorry` terms mark the statements for Comparator. The Solution is built separately, never imports the Challenge and has no proof holes. Import only one of these files in a Lean session, since each declares the same names. The permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

### Reading the definitions

* The type `D` is Mathlib's type of order-two diffeomorphisms. The topology `c2` uses the product atlas and compact-open tests on the value and first two derivatives. A test also checks that the expression is defined on the entire compact set. The equivalence with the radial model used in the construction is proved within the project.
* In `Main`, the map and its inverse are smooth. Recurrence is along times tending to infinity. The order of quantifiers gives one open set for all sufficiently close maps. In `NoApproximation`, the period may depend on the index.
* The measure space is Borel. The common list of 28 exponents is chosen before the almost-everywhere quantifier. In `RatesAt`, derivatives of iterates act on vectors orthogonal to the two radii. Radial extension computes the intrinsic derivative on these tangent vectors. The max and min growth formulas apply to **every** nonzero tangent vector at a regular point. The dimensions of the simultaneous forward and backward rate spaces give multiplicities. No assertion is made that all exponents of the same sign coincide.

### Scope and background

Smale's [Problem 10](https://doi.org/10.1007/BF03025291) asks whether each nonwandering point can be made periodic by an arbitrarily small perturbation in the specified differentiability class. Recurrence gives nonwandering, and $x\in O$ prevents such a perturbation even if the target is allowed to move sufficiently little. These two Comparator targets concern the $C^2$ topology. The consequence for stronger topologies uses the inclusion of sufficiently small higher-regularity neighborhoods into a $C^2$ neighborhood. This implication is outside the two comparison targets.

[Pugh's closing lemma](https://doi.org/10.2307/2373413) and [Mañé's ergodic closing lemma](https://doi.org/10.2307/2007021) allow $C^1$ perturbations. Control of two derivatives is a stronger requirement. The measure in the corollary shows failure of periodic approximation for almost every point relative to **one** invariant probability. The result makes no genericity assertion and gives no volume-preserving example. The Hamiltonian surface setting of [Asaoka and Irie](https://doi.org/10.1007/s00039-016-0386-3) has different hypotheses and a different closing conclusion. The four-dimensional construction mentioned in the manuscript is outside this project.

## Verification

Use Git and Elan with the pinned Lean 4.37.1 toolchain. The Mathlib commit in `lake-manifest.json` is `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`. From a fresh checkout on Linux with bubblewrap available, run the following commands as a non-root user.

```sh
lake exe cache get
sh verify.sh
lake comparator --config comparator.json
```

The cache command downloads dependency artifacts. The script builds the project, the two statement modules separately and the independent audit. It then replays project declarations and checks dependencies using the kernel environment. Comparator exports the two listed theorems, compares the statements, checks the axioms and rechecks the proofs. The local test procedure and Palomar's hosted verification are separate. A machine check does not determine whether a definition expresses the intended mathematics.

## Origin, human review and license

The development is a module-system port of the author's [v1.0.0 source release](https://github.com/dongchen-research/c2-closing-lemma/releases/tag/v1.0.0). The original archive was `C2_Closing_JournalV3_Lean.zip`, SHA-256 `84c94a997f651eaaf6bf49584845c248f0930216db9d2d478a347d5edffde7d5`. It is unnecessary to download that release to build these sources. Changes include explicit imports, public interfaces, local proof repairs, a separate statement and solution pair, and dependency checks on replayed declarations.

On December 24, 2026, Keith Burns suggested that Dong Chen study the closing problem with AI. In exchanges directed by Chen, ChatGPT Astra 6.3 produced an initial example in dimension 215, reduced the dimension to 28 and subsequently generated the paper-and-pencil argument and the original Lean formalization. ChatGPT Astra 6.3 and Claude also assisted with the literature, figures and exposition. OpenAI Codex prepared this port and its checks. The author reports checking and understanding the map construction and theorem statement. Human review of the proof is ongoing. See [formalization.yaml](formalization.yaml) for the source and review record.

The Lean project is distributed under [CC BY 4.0](LICENSE). Please credit Dong Chen, identify the source and indicate changes. External dependencies retain their own licenses.

## Guide to the development

| Manuscript | Declaration in the namespace `JournalV3` | Content |
| --- | --- | --- |
| Theorem 1.1, p. 1 | `theorem_1_1`, `Main` | Smooth diffeomorphism on S³ × S²⁵, a recurrent point, an open set and an open neighborhood in the full C² diffeomorphism group |
| Corollary 1.2, p. 2 | `theorem_1_1_and_corollary_1_2` | The same f and O, an invariant ergodic Borel probability, mass at least 3/14 on O, almost-everywhere nonapproximation and the common spectrum |
| After Theorem 1.1, pp. 1–2 | `no_approximation_in_O`, `smale_problem_10` | No moving periodic approximation in O and the negative answer for all integer orders at least 2 and for the smooth topology |
| Lemma 6.2, p. 33 | `segment_average`, `lemma_6_2` | Arbitrary compact metric space and continuous map, every weak cluster point invariant with the required mass, and recurrence in the compact set |
| Marked segments of Lemma 6.5, p. 36 | `visits`, `visit_density` | The 4ⁿ marked times among the first (14·4ⁿ−2)/3 iterates give a proportion strictly greater than 3/14 |
| Proposition 6.6, p. 37 | `proposition_6_6`, `Counts`, `RatesAt` | The support and mass hypotheses imply 13 negative, 1 zero and 14 positive Lyapunov exponents with multiplicity |

The proof chooses a supported ergodic probability by maximizing the mass of the intersection of the compact set with the support of the weak limit. The paper uses ergodic decomposition at this step. The dependency check in `JournalV3.lean` requires the new finite-segment lemma, the marked-time estimate, the supported measure, the exponent proof, the analytic Section 10 argument and the chart topology comparison. It rejects use of the two older corollaries or the older joint theorem in charts as shortcuts.

The name `lemma_6_2_segments` in the underlying project comes from an earlier version and concerns exponents. The numbering in `JournalV3.lean` follows the journal PDF.

## The C² topology

The file [C2_TOPOLOGY.md](C2_TOPOLOGY.md) describes the intrinsic identification, topology equality, convergence criterion and the proof in charts. The names below are in the namespace `Closing.Charts`.

* `regular_iff_contMDiff` identifies radial and manifold regularity, including C² and C∞.
* `radial_eq_atlas` identifies the topology induced by the radial profile with the topology generated by the usual forward chart tests. `tendsto_iff_uniform_on_compacts` gives the corresponding convergence criterion.
* `chartHomeomorph` gives the identification with the type `Diffeomorph model model M M 2`. The chart topology on that type is defined here using Mathlib’s atlas.
* `closing_in_charts` states the joint result with the neighborhood and the convergence of perturbations in that topology.

## The statements

Import `ClosingVerification` to access the following statements. See [OSELEDETS.md](OSELEDETS.md) for the proof of the multiplicative ergodic theorem and the transfer to the derivative.

* `Closing.Analytic.theorem_1_1` has type `Closing.Global.Statement`.
* `Closing.Analytic.theorem_1_1_explicit` exhibits the open sets in the manifold and in the full space of perturbations.
* `Closing.MET.oseledets` proves the 2-sided multiplicative ergodic theorem for a continuous cocycle on a family of subspaces of constant positive finite dimension over an ergodic homeomorphism of a compact metric space. The graph of the family is closed and each fiber map is injective.
* `Closing.Fold.Exponent.derivative_oseledets` applies the theorem on the tangent bundle of S³ × S²⁵. It gives a single list χ of 28 exponents for almost every point of the given ergodic probability.
* `Closing.Fold.Exponent.lemma_6_2_segments` applies to the specific segments of Section 6, with 𝒯ₙ terms and ν(𝒦) > 0. It gives the exact counts in Proposition 6.6.
* `Closing.Fold.Exponent.lemma_6_2` applies to an empirical accumulation point μ of increasingly long prefixes of the constructed blocks. For every ergodic invariant probability ν with supp ν ⊆ supp μ and ν(O) > 0 it proves `SignedSpectrum` at ν-almost every point. The hypothesis ν(𝒦) > 0 in Proposition 6.6 implies ν(O) > 0 since 𝒦 ⊆ O.
* `Closing.Analytic.corollary_1_2_strengthened` constructs f, x, O, the C² neighborhood V and ν together. It gives ν(O) ≥ 3/14. For ν-almost every y, approximation by periodic points of C² perturbations fails and the derivative at y has the sign multiplicities 13, 1 and 14 in increasing order.

The earlier statement `Closing.Analytic.corollary_1_2` remains available for the measure and nonapproximation conclusions alone.

`ClosingVerification/GlobalModel.lean` defines the manifold as the product of the unit spheres in real Euclidean spaces of dimensions 4 and 26. A diffeomorphism is a homeomorphism whose forward and inverse maps are C². The proof uses the radial extension on the 2 factors to define differentiability. The induced topology records the map, its first 2 derivatives, the inverse and its first 2 derivatives uniformly on the product of spheres. Smoothness means C∞ regularity in both directions. The perturbation need not preserve either factor.

Recurrence uses a sequence of iterate times tending to infinity. Exclusion quantifies over every point of the same open set and every positive natural number. The theorem has no assumptions on an input map, the parameter tuple, or the switch.

## Corollary 1.2 and the ergodic closing lemma

The proof retains the derivative estimates when passing from finite orbit segments to a measure. In `ExponentWindowRun.lean`, `weak_physical_ae` uses the support of μ to approximate each fixed finite piece of an orbit. The positions marked in the construction agree with actual visits to O. The proof of Proposition 6.6 applies `from_visits` and `spectrum_of_growth` in `ExponentFinal.lean`.

The earlier proof of Corollary 1.2 via `ergodic_windows` in `ExponentMeasure.lean` is also included. It selects a measure using compact sets of orbit windows. The journal check uses `JournalV3.supported_ergodic` and `JournalV3.marked_conclusions`.

In `ManePoint.lean`, `Closing.Mane.Approximable` allows both the periodic points and the perturbed maps to vary. The property passes to each fixed forward iterate. Almost every orbit for ν enters O, where the construction excludes periodic points of every map in V. Hence approximation fails almost everywhere for the same ν.

## Proposition 6.6 and the multiplicity of the zero exponent

Let e be the normalized chart at a mark pulled back by j iterates of the inverse diffeomorphism, where fʲ(x) is a mark and e(z) = x. Write ι for the embedding of the product of spheres. The quantity `lengths e f z v n` in `ExponentShift.lean` is the norm of D(ι ∘ fⁿ ∘ e) at z applied to v. The proof uses these derivatives for all iterates, including the times between visits.

In `ExponentFinal.lean`, `SignedSpectrum` includes the following conclusions. The regular basis is constructed in the proof.

* In `LyapunovSpectrum`, a basis of the tangent space gives the forward and backward logarithmic limits of every nonzero vector under the derivatives of the iterates. In `LyapunovSpaces`, the subspace E(a) is characterized by the 2 rates a and −a. Its dimension is the number of occurrences of a in χ. In particular dim E(0) = 1.

* In `Signature`, the maximum dimensions of uniformly exponentially expanding subspaces at the point are 14 forward and 13 backward. The nonzero vectors for which both logarithmic growth rates tend to 0 form a line with its origin removed.
* In `ForwardFlag`, the subspaces S ⊆ N in the 28-dimensional chart satisfy dim S = 13, dim N = 14, dim(N/S) = 1 and dim(ℝ²⁸/N) = 14. Exponential decay holds exactly on S, zero forward rate exactly on N ∖ S, and exponential growth exactly outside N. For every v in N ∖ S the limit of `log (lengths e f z v n) / n` is 0. Thus the middle multiplicity is the dimension of the quotient N/S. The set N ∖ S itself is larger than the punctured line of vectors of zero rate in both directions.

`RegularSpectrum.counts` in `ExponentRegular.lean` gives 13 negative entries, 1 zero entry and 14 positive entries. The proof of `spectrum_of_growth` first obtains χ by `derivative_oseledets`. At almost every point the chart and the tangent space give this same list by `TangentRegular.in_chart` and `TangentRegular.intrinsic`. These statements use all iterates. The formal proof uses the direct argument in Section 6 and does not require Katok’s closing lemma. The counts leave the numerical values of the nonzero exponents unspecified.

### Guide to the derivative estimates

All files in this table are under `ClosingVerification/`.

| Argument | Files |
| --- | --- |
| Derivatives of the constructed passages in the normalized coordinates | `ExponentCharts*.lean`, `ExponentCellTangent.lean`, `ExponentRuns.lean` |
| Invariant cones, distortion along a complete link and decomposition into sublinks | `ExponentCones.lean`, `ExponentSlope.lean`, `ExponentLink.lean`, `ExponentBlocks.lean`, `ExponentFull.lean` |
| Passage to the support, identification of the marks and the neutral line | `ExponentLimits.lean`, `ExponentAllMarks.lean`, `ExponentWeak.lean`, `ExponentWindowRun.lean` |
| Times between returns, growth in the ambient norm and changes of base point | `ExponentRates.lean`, `ExponentUniform.lean`, `ExponentAmbient.lean`, `ExponentShift.lean` |
| Stable plane and dimensions of the successive quotients | `ExponentBetween.lean`, `ExponentStable.lean`, `ExponentContract.lean`, `ExponentFiltration.lean` |
| Existence of the spectrum and dimensions of its spaces | `METTheorem.lean`, `METDerivative.lean`, `METIntrinsic.lean`, `METSpaces.lean` |
| Sign counts, selection of the map and final theorems | `ExponentRegular.lean`, `ExponentConstruction.lean`, `ExponentFinal.lean` |

## Reading the construction

The construction has 2 main parts. `Closing.Analytic.construction` in `Construction.lean` produces a single switch, including digit separation, geometry and rigidity. `Closing.Analytic.from_switch` in `ClosingVerification/Short/ShortMain.lean` uses those data to obtain recurrence and exclusion of periodic orbits. The final proof supplies the first result to the second.

| Part of the manuscript | Lean entry points |
| --- | --- |
| Section 2, 4 digits | `DigitSeparation.lean`, `ClosingVerification/DigitsReal.lean`, `ClosingVerification/DesignSeparation.lean` |
| Sections 3–5, realization and passage estimates | `ClosingVerification/GlobalModel.lean`, `ClosingVerification/GlobalTrapping.lean`, `ClosingVerification/PassageNormalized.lean`, `ClosingVerification/DataSupply.lean` |
| Section 6, recurrence | `ClosingVerification/TuningSelection.lean`, `ClosingVerification/Short/FiniteRecurrence.lean`, `ClosingVerification/Short/ShortMain.lean` |
| Sections 7–8, angular tests and exclusion | `ClosingVerification/AnalyticResponse.lean`, `ClosingVerification/WindowUniform.lean`, `ClosingVerification/Short/TailScales.lean`, `ClosingVerification/StripOrbit.lean` |
| Section 9, lifted quadrics | `ExplicitOval.lean`, `OvalProperties.lean`, `MovingMatch.lean`, `SolveInitial.lean`, `Retain.lean` |
| Section 10, rigidity and detection | `SectionTen.lean`, `RealBridge.lean`, `NominalSwitch.lean`, `Construction.lean` |

### Section 10

`C2.Transfer.section_ten` in `SectionTen.lean` states the equivalence between a constant response and a real vertical translation with zero response. Its hypotheses include algebraic independence, the weight conditions and the contact equations for the dual rows. They are discharged for the chosen real system in the construction.

The coordinate formulas are in `System.lean`, `Section10Rank.lean`, `Section10Clock.lean` and `Euler.lean`. The projection and separation arguments use `GenericCount.lean`, `GenericProjection.lean`, `PoleRemoval.lean`, `ContactDegree.lean`, `Conic.lean` and `Separate.lean`. The specialized compatibility proof is in `Full.lean`. The transfer to independent coefficients uses `Transfer.lean`, `Generic.lean` and `Bridge.lean`. The reduction from real clocks and descent to real translations use `CircleRigidity.lean` and `RealDescent.lean`.

### How the formal argument is organized

The proof reuses the earlier formalization of the dynamical estimates, with the digits, widths, coordinates and contact data made variable. The directory `Starting` treats the real geometry at a reference system. Its rows are identified with a particular projection of the same 22 forms in `NomRows.lean` and `Nominal.lean`. The joint stability proof in `Starting/Motion.lean` and `Retain.lean` allows both the coefficients and the prescribed ovals to vary.

Lean obtains a uniform separation tolerance near the rational reference digits by a small rational arithmetic argument and continuity. This supports the order of parameter choices in `ParameterChoice.lean`. The independent-parameter version of the digit lemma is also proved. The proof uses the local graph, sign, bounds, derivative rank and zero-set description of the ovals. It does not require a separate topological classification of every moving component as a circle.

### What the checks cover

The independent file `checks/C2StatementAudit.lean` proves a second version of the combined conclusion via finite marked orbit segments. The printouts from `checks/Audit.lean` expose intermediate statements. The dependency traversals for those files and JournalV3 run in `checks/Replay.lean` on the kernel environment reconstructed from the proof modules. This makes full logical dependencies visible even when a module hides implementation details.

The replay follows `checks/modules.txt` in dependency order, including the independent proof, JournalV3 and Solution. It excludes Challenge and the two checking programs. It starts with external imports and skips nonlogical compiler implementations. It checks all replayed logical declarations for unexpected axioms and traces each compared theorem to its named proof. The earlier twelve dependency checks and two separate proof-path checks are retained. Historical statements, citations and claims of priority are outside the check.
