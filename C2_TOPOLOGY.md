# The $C^2$ topology on $\mathrm{Diff}^2(S^3\times S^{25})$

## Statement

Put $M=S^3\times S^{25}$ and $A=\mathbb R^4\times\mathbb R^{26}$. Denote the inclusion by $\iota$ and the radial projection by
$$
 \pi(u,v)=(u/\|u\|,v/\|v\|).
$$
Only the values near $\iota(M)$ are used. For a map $g:M\to M$, put $\widetilde g=\iota\circ g\circ\pi$.

The radial topology in `GlobalModel.lean` records $g$, $g^{-1}$ and the first 2 derivatives of their radial extensions, uniformly on the embedded product. For the chart topology we use Mathlib's product stereographic atlas. Given charts $c,d$, write
$$
 U_{c,d}(g)=\{z\in c(\operatorname{dom}c):g(c^{-1}z)\in\operatorname{dom}d\},
 \qquad G_{c,d}(g)=d\circ g\circ c^{-1}.
$$
A subbasic open set requires a compact set $K$ to lie in $U_{c,d}(g)$ and the triple $(G,DG,D^2G)$ to map $K$ into a prescribed open set. All tests use the forward map $g$.

In the namespace `Closing.Charts`, `radial_eq_atlas` proves equality of the 2 topologies on the project's type of diffeomorphisms. The theorem `tendsto_iff_uniform_on_compacts` gives the following equivalent criterion for convergence along an arbitrary filter. For each pair $c,d$ and each compact $K\subset U_{c,d}(g)$, eventually $K\subset U_{c,d}(g_i)$ and
$$
 (G_i,DG_i,D^2G_i)\longrightarrow (G,DG,D^2G)
 \quad\text{uniformly on }K.
$$
Here $G_i=G_{c,d}(g_i)$ and $G=G_{c,d}(g)$. The theorem `radial_eq_of_cover` also applies to every covering by charts satisfying the smoothness conditions in `C2Chart.lean`.

The theorem `regular_iff_contMDiff` identifies radial regularity with intrinsic manifold regularity through order $\infty$. Thus the result applies to the full diffeomorphism group. The homeomorphism `chartHomeomorph` identifies the radial model with Mathlib's type of $C^2$ diffeomorphisms equipped with the chart topology defined here. It keeps the maps and their inverses unchanged. The statement `closing_in_charts` gives Theorem 1.1 and the strengthened Corollary 1.2 together. Its perturbations are intrinsic diffeomorphisms. The Lyapunov spaces are computed on the tangent spaces of the same map as in `OSELEDETS.md`.

## Proof

Let $P$ be a topological space of parameters. Compact-open tests are equivalent to joint continuity of the coordinate values and derivatives in the parameter and point, with the set of admissible pairs open. To pass from the tests to joint continuity, take a compact neighborhood of the given point inside the chart domain. The converse follows by the tube lemma.

Radial control gives joint control in charts by writing
$$
 d\circ g\circ c^{-1}
   =(d\circ\pi)\circ\widetilde g\circ(\iota\circ c^{-1}).
$$
Conversely, near an admissible point,
$$
 \widetilde g=(\iota\circ d^{-1})\circ G_{c,d}(g)\circ(c\circ\pi).
$$
These identities hold on neighborhoods, so the first 2 derivatives agree there by the chain rule. Compactness turns joint control on the sphere product into uniform control.

It remains to control the inverses. Compactness of $M$ gives joint continuity of the inverse values by projecting a closed set. In local coordinates write $F\circ H=\mathrm{id}$ for the forward and inverse maps. Then
$$
 DH(y)=(DF(H(y)))^{-1},\quad
 D^2H(y)[v,w]=-DH(y)D^2F(H(y))[DH(y)v,DH(y)w].
$$
Continuity of inversion on invertible operators and the twice differentiated identity give the required continuity. These arguments apply to every parameter space, so applying them to the identity map with each of the 2 topologies gives equality.

## Files

The following sources are in `ClosingVerification/`.

| Argument | Lean files |
| --- | --- |
| Smooth charts and intrinsic regularity | `C2Chart.lean`, `C2Stereo.lean`, `C2Manifold.lean`, `C2Diffeomorph.lean` |
| Compact-open tests and uniform convergence | `C2Tests.lean`, `C2UniformTests.lean`, `C2CompactOpen.lean` |
| Composition and recovery of derivatives | `CenterJoint.lean`, `C2Coordinates.lean`, `C2Recovery.lean` |
| Inverse maps | `C2Inversion.lean`, `C2ChartInverse.lean` |
| Equality and transfer to intrinsic diffeomorphisms | `C2Topology.lean`, `C2Atlas.lean`, `C2Homeomorph.lean` |
| The joint statement in the chart topology | `C2Closing.lean` |

The journal check uses the homeomorphism between the radial and chart models. For orders s ≥ 2, `JournalV3.higherTopology` adds compact-open tests of all derivatives of orders 3 through s in the same atlas, including every finite order when s = ∞. The map that forgets the extra regularity is continuous by `JournalV3.forget_continuous`. The conclusion for all these orders is `JournalV3.smale_problem_10`.
