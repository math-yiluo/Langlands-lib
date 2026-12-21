# Integrability after Borel subtraction on split GL₂ over ℚ

`Langlands.TraceFormula.GeometricKernel.GLTwo.ApplicationStatement` concerns
$G=\mathrm{GL}_2$ and $X=Z G(\mathbb Q)\backslash G(\mathbb A)$ with the
positive real split centre $Z$ and `RestrictionSplitCentre.canonicalMeasure`.
The signed inverse transpose $\theta_0$ of `GLTwoTwist` is pinned and
nonidentity. Take either $\theta=1$ or $\theta=\theta_0$ and a continuous
circle character $\omega$ trivial on $G(\mathbb Q)$ and $Z$. Take a test
in `CompactSmoothAdelicGLTest ℚ 2`, the span of smooth compact real and
compact finite level tensors. Pull it back by the adelic matrix
homeomorphism and average over $Z$ with `positiveCentreHaarMeasure` as in
`GLTwo.average`.

For each fixed real $t=\alpha(T)$ the expression
$$
 K_{\widetilde G}(x,x)-\sum_{\delta\in B(\mathbb Q)\backslash G(\mathbb Q)}
  1_{\{\alpha(H(\delta x))>t\}}K_{\widetilde B}(\delta x,\delta x)
$$
is bounded on $G(\mathbb A)$ and is the pullback of a measurable,
absolutely integrable function on $X$. The Borel term uses the probability
measure on the quotient of the upper unitriangular group. For the identity
and trivial character the quotient function equals `quotientDiagonal t f`,
which is integrable. The bound may depend on the test, character, twist
and parameter. This statement concerns the total signed diagonal. It
does not assert absolute convergence after separating the two signs or
a sum of norms over semisimple classes.

## Origin and rank-one estimate

Labesse–Waldspurger, *La formule des traces tordue*,
`labesse-waldspurger-2012-friday-morning-seminar`, folder SHA-256
`5ec894a8148b92d96ef54d26f3245627224c138065bd401f535c05ec7a13cd71`,
file `1204.2888.tex`, SHA-256
`05ed4ee94565290cfd17270875e0febc0ab9683afa14101cca9873cea70611ae`,
lines 8468–8474, 8617–8623, 9443–9456, 9513–9519, 9562–9586 and
9864–9874, gives the conventions and the sufficiently regular convergence
theorem. Arthur, `arthur-1978-trace-formula-reductive-groups-I`, SHA-256
`80ec482ea894e3af960e79cc1316ac2c2e806ad466f92c106650a59a0b2f17cc`,
pp. 924 and 938 (PDF pp. 14 and 28), uses the full radical integral and
both arguments translated by $\delta$ on the norm-one quotient. In rank
one the complementary dimensions are zero and one and the dual weight
is a positive multiple of the simple root. This gives the displayed
signs and strict cutoff. Identification with the full radical integral
requires unfolding.

The all-parameter bound is a rank-one strengthening in the total kernel.
On bounded Siegel heights it calls for local boundedness. At sufficiently
large height $u$ depending on $t$, only the identity Borel coset contributes.
The two twists fix the radical. With $y=\theta(x)$ one can compare the
full kernel at $(x,y)$ with its radical average at $(x,ny)$. The common
support estimate in `GLTwo.GeometryStatement` gives at most $M e^u$
rational terms, all in the Borel. For the representatives in
`GLTwo.OscillationStatement` the variation per term is at most $L e^{-u}$.
Thus the signed difference costs at most $ML$ before integration over the
probability quotient. The canonical quotient has finite volume.
