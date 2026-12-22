# Integrability after Borel subtraction on split GL₂: the proof

`Langlands.TraceFormula.GeometricKernel.GLTwo.application_of` proves
[ApplicationStatement](GLTwoApplication.md) from the eight propositions
`CentralAverageStatement` ([Central](Central.md)),
`ParabolicDescentStatement` ([Descent](Descent.md)),
`DiagonalDescentStatement` ([Diagonal](Diagonal.md)),
`GLTwo.CutoffStatement` ([GLTwoCutoff](GLTwoCutoff.md)),
`GLTwo.DescentStatement` ([GLTwoDescent](GLTwoDescent.md)),
`GLTwo.PinnedStatement` ([GLTwoPinned](GLTwoPinned.md)),
`GLTwo.GeometryStatement` ([GLTwoGeometry](GLTwoGeometry.md)) and
`GLTwo.OscillationStatement` ([GLTwoOscillation](GLTwoOscillation.md)),
taken as hypotheses. The argument is the rank-one cusp estimate described
on the statement page.

`Langlands.TraceFormula.GeometricKernel.GLTwo.application` is the
unconditional result: it applies `application_of` to the proofs of the
eight inputs, imported from these modules,

| Input | Proof | Module |
| --- | --- | --- |
| `CentralAverageStatement` | `centralAverageStatement` | [CentralProof](CentralProof.md) |
| `ParabolicDescentStatement` | `parabolicDescent` | [DescentProof](DescentProof.md) |
| `DiagonalDescentStatement` | `diagonalDescent` | [DiagonalProof](DiagonalProof.md) |
| `GLTwo.CutoffStatement` | `GLTwo.cutoffStatement` | [GLTwoCutoffProof](GLTwoCutoffProof.md) |
| `GLTwo.DescentStatement` | `GLTwo.descentStatement` | [GLTwoDescentProof](GLTwoDescentProof.md) |
| `GLTwo.PinnedStatement` | `GLTwo.pinnedStatement` | [GLTwoPinnedProof](GLTwoPinnedProof.md) |
| `GLTwo.GeometryStatement` | `GLTwo.geometryStatement` | [GLTwoGeometryProof](GLTwoGeometryProof.md) |
| `GLTwo.OscillationStatement` | `GLTwo.oscillationStatement` | [GLTwoOscillationProof](GLTwoOscillationProof.md) |

(the first three in the namespace `Langlands.TraceFormula.GeometricKernel`).
So `ApplicationStatement` holds with no hypotheses: the involution `pinned`
is pinned and is not the identity; for every test and every $t$ the
identity specialization agrees with `quotientDiagonal`, which is integrable
for the canonical measure; and for the identity and for `pinned`, with every
admissible character $\omega$, `twistedQuotientDiagonal` is measurable,
descends from `twistedDiagonal`, `twistedDiagonal` is bounded, and
`twistedQuotientDiagonal` is integrable for the canonical measure.

Throughout, $G=\mathrm{GL}_2$ over $\mathbb Q$, $f$ is the pullback of a
test in `CompactSmoothAdelicGLTest ℚ 2`, $f_1$ is its central average
`average f`, $\theta$ is the identity or the pinned involution, $\tau$ is
its action on $G(\mathbb A)$ and $\omega$ is a continuous circle character
trivial on $G(\mathbb Q)$ and on the positive centre $Z$.

## What the inputs give directly

`GLTwo.PinnedStatement` gives that the involution is pinned and
nonidentity, the equality of the identity specialization with
`quotientDiagonal`, and for each admissible $\theta,\omega$: measurability of
`twistedQuotientDiagonal`, its descent equation, local boundedness and
left invariance of `twistedDiagonal` under $ZG(\mathbb Q)$, the formulas
$$
K^\theta(x,y)=\omega(y)K(x,\tau y),\qquad
K^\theta_B(x,y)=\omega(y)K_B(x,\tau y),
$$
the summation of the Borel term over any choice of coset representatives,
and a compact enlargement $D_1$ of each compact family $C$ such that
$\tau$ maps Siegel points over $C$ to Siegel points over $D_1$ with the same
parameter. `GLTwo.OscillationStatement` gives continuity and compact
support of $f$. The support clause of `CentralAverageStatement`, applied
with $C=\operatorname{tsupport} f$, shows that $f_1(g)\neq0$ implies
$zg\in\operatorname{tsupport}f$ for some $z\in Z$.

## The uniform bound

Fix $t$. By `GLTwo.GeometryStatement` there are a compact $C_0$ and $u_0$
such that every point is, modulo $ZG(\mathbb Q)$, a Siegel point
$b\,\mathrm{ray}(u)\,k$ with $b,k\in C_0$ and $u\ge u_0$. The lemma
`exists_bound_of_siegel` reduces boundedness of a locally bounded left
invariant function to a bound on Siegel points with $u\ge U$: the Siegel
points with $u_0\le u\le U$ lie in the continuous image of
$C_0\times[u_0,U]\times C_0$, which is compact because `ray` is continuous.

For large $u$ let $x$ be a Siegel point over $C_0$ and $y=\tau x$. The
height estimate of `GLTwo.GeometryStatement` on $C_0$ gives $L$ with
$|\alpha(H(x))-u|\le L$ and $\alpha(H(\gamma x))\le L-u$ for rational
$\gamma$ outside the Borel. If $u\ge L+|t|+1$ the cutoff is $1$ at $x$ and
$0$ at every such $\gamma x$. The lemma `eq_of_identity_coset` chooses
coset representatives with $1$ for the trivial coset and identifies the
Borel term with $K^\theta_B(x,x)$. Hence
$$
\Bigl|\,\text{twisted diagonal at }x\,\Bigr|=|K(x,y)-K_B(x,y)|.
$$

Take $D_1\supseteq C_0$ from `GLTwo.PinnedStatement`, then compact
radical representatives $R$, an enlargement $D_2\supseteq D_1$ and $L_2$
from `GLTwo.OscillationStatement` applied to $D_1$. Then $x$, $y$ and $ny$
for $n\in R$ are Siegel points over $D_2$ with parameter $u$, and
$|f_1(g\,y^{-1}ny)-f_1(g)|\le L_2e^{-u}$ for all $g$. The support count
of `GLTwo.GeometryStatement` for $D_2$ and $\operatorname{tsupport}f$
gives $M$ and, for $u\ge M$, a finite set $T$ of Borel elements with
$|T|\le Me^u$ containing every rational $\gamma$ with $f_1(x^{-1}\gamma y)\ne0$
and every $\gamma$ with $f_1(x^{-1}\gamma ny)\neq0$, $n\in R$.

`GLTwo.DescentStatement` writes $K(x,y)$ as the rational sum, $K_B(x,y)$
as the integral of the Borel sums over the probability quotient of the
radical, and gives integrability of the integrand. The lemma
`norm_sub_integral_le_of_finset` then bounds $|K(x,y)-K_B(x,y)|$: both sums
are finite sums over $T$, each quotient point has a representative in
$R$, and $x^{-1}\gamma ny=(x^{-1}\gamma y)(y^{-1}ny)$. The difference is at
most $|T|L_2e^{-u}\le ML_2$ at every point of the quotient, hence after
integration against the probability measure. With
$U=\max(M,L+|t|+1)$ this gives the bound $ML_2$ on Siegel points with
$u\ge U$, and so a bound on all of $G(\mathbb A)$.

## Integrability

`twistedQuotientDiagonal` evaluates `twistedDiagonal` at a representative,
so it has the same bound. It is measurable, and
`RestrictionSplitCentre.canonicalMeasure_isFiniteMeasure` from
[AdelicCanonicalProbabilityMeasure](../../Global/AdelicCanonicalProbabilityMeasure.md)
makes the canonical measure finite. `Integrable.of_bound` gives
integrability. For the identity and trivial character the identity
specialization rewrites `quotientDiagonal` as this function.
