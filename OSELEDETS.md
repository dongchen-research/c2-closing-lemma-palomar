# The multiplicative ergodic theorem used in Section 6

## Statement

Let $f:X\to X$ be a homeomorphism of a compact metric space and let $\mu$ be an ergodic invariant Borel probability. Let $T_x$ be a family of $d$-dimensional subspaces of a finite-dimensional real normed space $U$, where $d>0$ and $\{(x,v):v\in T_x\}$ is closed. Suppose $A:X\to\mathcal L(U)$ is continuous, $A(x)T_x\subset T_{f(x)}$ and $A(x)|_{T_x}$ is injective. Thus the restriction maps $T_x$ onto $T_{f(x)}$.

The theorem `Closing.MET.oseledets` in `ClosingVerification/METTheorem.lean` gives a list $\chi=(\chi_1,\ldots,\chi_d)$ such that for $\mu$-almost every $x$ there is a basis $b_1,\ldots,b_d$ of $T_x$ with the following property. For $v=\sum_i c_i b_i\ne 0$ we have

$$
 \lim_{n\to\infty}\frac1n\log\|A_x^n v\|=\max_{c_i\ne0}\chi_i,\qquad
 \lim_{n\to\infty}\frac1n\log\|A_x^{-n} v\|=-\min_{c_i\ne0}\chi_i .
$$

Here $A_x^n$ denotes the cocycle and negative iterates use the inverses on the fibers. The same list works on a set of full measure. The same basis at $x$ works for all the vectors and both limits. In Lean, `RegularOrbit` records the propagated vectors for every integer time, and `Rate` gives positivity of the norm and the logarithmic limit.

This is the finite-dimensional form needed for Proposition 6.6. It applies to continuous cocycles over a compact base. It makes no assertion about general measurable cocycles or measurable choices of bases.

## Proof

We use the triangular reduction in Oseledets' proof [1]. See also [2, §5.3, equations (5.4)–(5.9)]. The files below are under `ClosingVerification/`.

First choose an equivalent Euclidean norm on $U$. The bundle of orthonormal frames in $T_x$ is compact. Apply Gram–Schmidt to the image of a frame under $A(x)$. This gives a homeomorphism of the frame bundle and an upper triangular matrix $R$ with positive diagonal. The inverse is obtained by applying Gram–Schmidt to the inverse on the preceding fiber. See `METEuclidean.lean`, `METFrameQR.lean` and `METFrame.lean`.

Choose an ergodic invariant probability on the frame bundle which projects to $\mu$. For existence, lift a generic point for a countable dense family of continuous functions and take a limit of the empirical measures. The invariant lifts form a compact face of the set of invariant probabilities. An extreme point of this face is ergodic. Apply the ergodic theorem to $\log R_{ii}$ in both time directions. All the limits are determined by this single lifted probability. The projection of the set of good frames has full measure, as follows by approximation from within by compact sets. See `METErgBirkhoff.lean`, `METErgLift.lean` and `METErg.lean`.

Write $R_n$ for the triangular matrices along such an orbit. We construct an upper triangular matrix $Q_n$ for each $n\in\mathbb Z$ such that

$$
 Q_{n+1}=R_n Q_n.
$$

The diagonal factors are obtained by products. In column $j$, solve the equations for the entries above the diagonal from the bottom up. Dividing by the diagonal solution in row $i$ reduces each equation to $w_{n+1}-w_n=h_n$. When $\chi_i\ne\chi_j$, sum the tail in the direction in which $h_n$ decays exponentially. When $\chi_i=\chi_j$, sum from time 0. For every $\varepsilon>0$ we get

$$
 |Q_n(i,j)|\le C_\varepsilon e^{n\chi_j+\varepsilon |n|},\qquad
 Q_n(j,j)^{-1}\le C_\varepsilon e^{-n\chi_j+\varepsilon |n|}.
$$

See `METScalarBase.lean`, `METScalarBounds.lean`, `METScalar.lean`, `METGrowth.lean`, `METDiagonal.lean` and `METColumns.lean`.

The upper bound for the norm of $Q_n c$ follows by summation. To get the lower bound, divide the equations for $Q_n c$ by the norm of the corresponding vector and solve for the normalized coefficients by backward substitution. The reciprocal diagonal estimates give a lower bound for $\|Q_n c\|$ for each $i$ with $c_i\ne0$. This also handles repeated exponents. Reversing time gives the second limit. See `METVector.lean`, `METBasis.lean`, `METOrbit.lean` and `METTheorem.lean`.

## The derivative and its Lyapunov spaces

For $M=S^3\times S^{25}$ the tangent space at $x=(p,q)$ is $p^\perp\times q^\perp$. It has dimension 28. The differential of the radial retraction fixes exactly this space. The differential of the radial extension of $f$ maps it isomorphically onto $T_{f(x)}M$. The inverse on this space is the differential of the extension of $f^{-1}$. These facts verify the hypotheses of the theorem. See `METTangent.lean`, `METTransport.lean` and `METDerivative.lean`.

The chain rule identifies the propagated vectors with $Df_x^{\pm n}v$ for every $n\ge 0$. It also transfers the same list of exponents to the chart at a mark pulled back by a finite number of iterates. See `METIntrinsic.lean`, `METChart.lean` and `METDerivative.lean`.

For $a\in\mathbb R$ let $E_x(a)$ be the span of the basis vectors with exponent $a$. The maximum and minimum formulas show that for $v\ne 0$,

$$
 v\in E_x(a)\quad\Longleftrightarrow\quad
 \lim_{n\to\infty}\frac1n\log\|Df_x^n v\|=a
 \quad\text{and}\quad
 \lim_{n\to\infty}\frac1n\log\|Df_x^{-n}v\|=-a.
$$

In particular this space is determined by the derivative. In `METSpaces.lean`, `level_dim` and `level_limits` give its dimension and this characterization.

## Proposition 6.6 and Corollary 1.2

In `ExponentFinal.lean`, `lemma_6_2_segments` uses the first $\mathcal T_n$ iterates, starting at time 0, for any choice of the type 1 triple in the level $n+2$ link. Lean indexes the levels starting at 0. The empirical measure at index $\mathcal T_n-1$ has $\mathcal T_n$ terms. `Unfold.returnTime_formula` gives $\mathcal T_n=(14\cdot4^n-2)/3$. The more general `lemma_6_2` allows increasingly long prefixes. It suffices to assume $\nu(\mathcal O)>0$, since $\mathcal K\subset\mathcal O$.

At a regular point the projection of a forward expanding plane onto the positive coordinates of the regular basis is injective. The analogous projection in backward time uses the negative coordinates. Thus the estimates at the marks give at least 14 positive and 13 negative exponents. A nonzero vector with forward rate 0 gives an index with $\chi_i=0$. Since $14+13+1=28$, these are the exact multiplicities. See `RegularSpectrum.counts_of_zero` in `ExponentRegular.lean`.

The proof of `corollary_1_2_strengthened` uses the direct argument of Section 6. The theorem supplies $f,x,\mathcal O,\mathcal V,\nu,\chi$ simultaneously. In particular $\nu(\mathcal O)\ge 3/14$, $\dim E_y(0)=1$ and periodic approximation under $C^2$ perturbations fails for $\nu$-almost every $y$. The proof is independent of Katok's closing lemma.

## References

[1] V. I. Oseledets, [A multiplicative ergodic theorem. Ljapunov characteristic numbers for dynamical systems](https://www.mathnet.ru/eng/mmo214), Trans. Moscow Math. Soc. **19** (1968), 197–231.

[2] L. Barreira and Ya. Pesin, [Smooth ergodic theory and nonuniformly hyperbolic dynamics](https://doi.org/10.1016/S1874-575X%2806%2980027-5), Handbook of Dynamical Systems, Vol. 1B, Elsevier, 2006, §5.3.
