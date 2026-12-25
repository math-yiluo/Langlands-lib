# Proof of the central Schwartz data on the completed standard induction

`Langlands.TraceFormula.Ordinary.WeightedCharacter.RGroup.rationalSchwartz`
proves `RGroup.RationalSchwartzStatement`. It combines four results that the
module imports: the normalized induction estimates `RGroup.rationalInduction`,
the fixed-space comparison `RGroup.smoothBasis`, the central height descent
`centralQuotientHeight`, and the square integrability of the spherical
function `rationalXiSquareIntegrable_of_upperBound` with `rationalXiUpperBound`.
Three private lemmas of the file do the rest: `scalar_induced`,
`scalar_completion` and `fixed_bound`.

## The compact open subgroup and the first three conclusions

`RGroup.rationalInduction` gives a compact open subgroup $K$ with
$G(F)=P_0(F)K$, where $P_0$ is the minimal standard parabolic. The same $K$
works for every standard Levi $M=M_I$, every irreducible admissible $\pi$ of
$M(F)$ and every central subgroup $C$ of $M(F)$ with a Haar measure on
$M(F)/C$ for which $\pi$ is square integrable modulo $C$. For each such datum
the normalized induction $A$ is nonzero, admissible and unitarizable, and its
smooth coefficients are $\Xi_K$-bounded: for every vector $w$ and smooth
functional $\ell$ there is $c>0$ with $|\ell(A(g)w)|\le c\,\Xi_K(g)$, where
$\Xi_K$ is `rationalXi` for $K$. The proof takes $K$ and returns the first
three conclusions unchanged.

## The central subgroup lies in the Levi and in the minimal parabolic

Let $Z$ be a closed subgroup of the center of $G(F)$.
`RationalPointFamily.canonicalPointCentralizerComparison` identifies the
points of the torus centralizer, `centralizerPoints i`, with the centralizer in
$G(F)$ of the torus points. A central subgroup lies in every centralizer, so
$Z$ lies in `centralizerPoints i`. Then
`centralizerPoints_le_standardLeviPoints` gives $Z\le M(F)$, which is the
required witness, and `centralizerPoints_le_standardParabolicPoints` gives
$Z\le P_0(F)$.

## The height

Fix a closed matrix realization $\rho_{\rm mat}$ of positive degree and put
$\sigma=$ `rationalHeight` $\rho_{\rm mat}$. Let $L$ be
`rationalHeightCompactOpen`, the compact open subgroup
$\rho_{\rm mat}^{-1}(\mathrm{GL}_N(\mathcal O))$. The height $\sigma$ is
nonnegative (`rationalHeight_nonneg`), continuous (`continuous_rationalHeight`),
bi-invariant under $L$ (`rationalHeight_mul_mul`), and its sublevel sets are
compact (`isCompact_rationalHeight_le`). With these inputs,
`centralQuotientHeight` applied to $Z$, $\sigma$ and $L$ shows that
$\tau(g)=\inf_{z\in Z}\sigma(zg)$, which is `centralInfHeight Z σ`, is
nonnegative, continuous, left $Z$-invariant and bi-invariant under $L$, and
that $\{\tau\le d\}\subseteq Z\cdot\{\sigma\le d\}$ for every real $d$. It also
supplies the descent of the damped square integral used below.

## The fields of `SchwartzData`

Let $\zeta$ be a circle-valued character of $Z$ with
$\pi(z)=\zeta(z)$ on $\pi$, and let $b$ be an invariant positive definite form
on $A$. The hypotheses give the fields `central`, `closed` and `compatible`.
`rationalXi_pos` gives `positive`. The properties of $\tau$ above give
`nonneg`, `continuous` and `invariant`, give `level` with the subgroup $L$, and
give `sublevels` with the compact set $D=\{\sigma\le d\}$.

**Scalar action.** `scalar_induced` shows $A(z)f=\zeta(z)f$ for $z\in Z$ and
every induced function $f$. Right translation evaluates $f$ at $xz$, which is
$zx$ because $z$ is central. View $z$ as an element of $P_I(F)$ through
$M(F)\le P_I(F)$ and apply the covariance equation
`Langlands.Aubert.General.normalizedInductionFunctor_covariant`:
$f(zx)=\delta^{1/2}(z)\,\pi(\mathrm{pr}(z))f(x)$. The positive half modulus is
$1$ on central elements (`closedHalfCharacter_eq_one_of_mem_center`), and the
projection to the Levi fixes $z$ (`IsSemidirectDecomposition.projection_levi`).
So $f(zx)=\pi(z)f(x)=\zeta(z)f(x)$. Then `scalar_completion` passes the equation
to the Hilbert completion: $x\mapsto A(z)x$ and $x\mapsto\zeta(z)x$ are
continuous and agree on the dense image of the smooth vectors, so they agree
everywhere (`DenseRange.equalizer`). This is the field `scalar`.

**Fixed spaces and coefficients.** $L$ makes the type of compact open
subgroups nonempty, so compact open subgroups are cofinal among open subgroups
(`CompactOpenSubgroup.cofinal`). For a compact open subgroup $J$,
`fixed_bound` applies `RGroup.smoothBasis` to the admissible representation
$A$ and the form $b$. The $J$-fixed space of the completion is finite
dimensional, which is the field `finite`, and it is the image of the smooth
$J$-fixed vectors. Write two $J$-fixed vectors of the completion as
$\iota v$ and $\iota w$, where $\iota$ is the map `b.toHilbert` of smooth
vectors into the completion. Since the completed operator extends $A(g)$
(`completedRepresentation_toHilbert`) and the inner product extends $b$
(`inner_toHilbert`), their coefficient is
$\langle \iota v, A(g)\iota w\rangle=b(v,A(g)w)$, and
`InvariantPositiveForm.toSmoothDual` makes $b(v,-)$ a smooth functional. The $\Xi_K$-bound of $A$ at $w$ and this
functional gives $c>0$ with $|b(v,A(g)w)|\le c\,\Xi_K(g)$ for all $g$. This is
the field `bound`.

**Damped square integrability.**
`exists_constantTermPremises_of_joint jointSpecialCompactBasisExistence` gives
a compact open subgroup $K_0$ with a simultaneous standard basis and a finite
Cartan covering. With these, `rationalXiSquareIntegrable_of_upperBound
rationalXiUpperBound`, applied to $K$, $\rho_{\rm mat}$ and the Haar measure
$\mu_G$, gives $d\in\mathbb N$ with
$$\int_{G(F)}\Xi_K(g)^2(1+\sigma(g))^{-d}\,d\mu_G(g)<\infty .$$
The function $\Xi_K$ is continuous (`continuous_rationalXi`) and left
$Z$-invariant: `rationalXi_mul_of_mem_center` applies since $Z\le P_0(F)$ and
$Z$ is central. So the last clause of `centralQuotientHeight`, for the
compatible measures $\mu_G,\mu_Z,\mu_Q$, shows that
$q\mapsto\Xi_K(g_q)^2(1+\tau(g_q))^{-d}$ is integrable on $Z\backslash G(F)$,
where $g_q$ is the representative `q.out` of $q$. This is the field
`integrable` with exponent $s=d$.
