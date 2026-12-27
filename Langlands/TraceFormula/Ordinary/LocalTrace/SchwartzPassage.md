# Hecke to Schwartz extension for the two local expansions

The identities in J. Arthur, *A stable trace formula III. Proof of the main
theorems*, §6, pp. 74–77, involve distributions on two copies. This module
gives sufficient analytic hypotheses for the passage from Hecke to Schwartz
tests in (6.3) and (6.4), and deduces (6.1) and (6.2) by the recursion in
`LocalTrace.Invariant`. The criteria below are derived by continuity,
density and finite induction. They are not asserted as estimates from §6.

## Models and density

`SchwartzData` supplies each Levi $L$ with a set of points $X_L$ and two
`TestModel`s on $X_L\times X_L$. The intended models have central character
$\zeta\times\zeta^{-1}$. Their identification with the particular group
and character, as well as the dense inclusion in the Schwartz topology,
are input data. The use of a space on the product allows a descended test
to be a sum of tensors even if the original test is $f_1\otimes\bar f_2$.
The model also supplies the split ranks, the values of $J^L$ on Schwartz
tests, and the proper Levi lifts. `tests` makes these into the data for
invariantization. Neither linearity nor continuity is part of this
construction.

`embed` chooses the continuous linear inclusion of Hecke tests given by
`TestModel.DenseInclusion`. It preserves values at every point and has
dense range. `extend` uses the closed equalizer of two continuous functions
with values in $\mathbb C$ to extend an identity from this range. This
argument works for the specified topologies without choosing sequences of
approximants.

## Continuity and convergence of the terms

For a family $k_f$ on a measured space $(A,\mu)$, `ContinuousDensity` means
that there is a continuous map $f\mapsto T_f\in L^1(\mu)$ such that
$T_f=k_f$ almost everywhere for each $f$. In particular $k_f$ is integrable
and its integral varies continuously, by composition with integration on
$L^1$. The null set may depend on $f$.

`ContinuousDensity.of_majorant` gives a sufficient estimate for this
condition. Suppose $k_0=0$, each $k_f$ is almost everywhere strongly
measurable, $b$ is integrable and for each $f,g$ one has almost everywhere

$$ \lvert k_f(a)-k_g(a)\rvert\le p(f,g)b(a). $$

Assume $p(f,f)=0$ and $g\mapsto p(g,f)$ is continuous at $f$. Comparison
with $g=0$ gives integrability. Taking the $L^1$ norm of the difference
gives the bound $p(g,f)\int b\,d\mu$ for $\|T_g-T_f\|_1$, which tends to
zero as $g\to f$.

`GeometricBounds` uses this continuity in $L^1(d\gamma)$ for the
noninvariant weighted orbital integrals. `SpectralBounds` uses it in
$L^1(d\tau)$ for the product of the discrete index with the weighted
character. In each case only pairs $M\le L$ are required. The two sides
are continuous by finite summation with the Weyl ratios and signs in
`Tests.coeff`. If $J^L$ is continuous and agrees with each side on Hecke
tests, `geometricExpansion` and `spectralExpansion` give the respective
equalities on Schwartz tests. The construction presupposes values of $J^L$
there and proves agreement with the expansions.

## Invariantization

`Geometric.integrable_of_orbital` uses only integrability of the
noninvariant terms. Fix $M$ and induct on $L$. In the subtraction defining
$I_M^L$, each term at $N<L$ is zero for $M\not\le N$ and integrable by
induction at the descended test otherwise. This proves integrability of
the invariant orbital terms and justifies the integral and finite sum
exchange in `Geometric.integral_orbital`.

`canonical` extends the diagonal and proper Levi character identities from
Hecke tests if the character values, traces and traces of descended tests
are continuous for each parameter. It requires continuity only after
taking the invariant image of a lift. Given `Spectral.Canonical`,
`integrable_discrete` deduces convergence of the discrete term from the
diagonal spectral estimate. Finally `invariant_expansions` proves both
invariant identities under the two Hecke identities, the two continuity
conditions in $L^1$, continuity of $J^L$ and canonical normalization.
The group-specific Hecke identities and the estimates for the actual
integrands remain hypotheses of this result.
