# Unfolding the intermediate geometric diagonal

Fix a twisted parabolic index $J$, a parameter $t$ and a translating element
$z$. The summand `relativeIntegrand` in `intermediateDiagonal_eq_tsum` is

$$
 u(x) = D_J^t(x)\,
 \Gamma_{J,\mathrm{top}}(H(x)-t,H(x)-H(xz)),
$$

where $D_J^t$ denotes `relativeDiagonal`. This internal definition isolates
the function on $P_J(F)\backslash G(\mathbb A)^1$ in the conjugation
calculation of `GeometricKernel.RelativeDiagonal`.

`continuous_kernel` applies `parabolicDescent` to the centrally averaged
test function. Composing its continuous two-variable kernel with the
diagonal gives a measurable function. The inner coset sums are countable
because $G(F)$ is discrete in a second countable group. Multiplication by
the measurable orbit cutoffs, countable sums and finite sums therefore give
`measurable_relativeIntegrand`. The rational invariance of both factors
gives `relativeIntegrand_mul`.

For a measurable left $P_J(F)$-invariant $u$, `unfold_parabolicNormOne`
considers a function $v$ equal pointwise to the sum of $u(\delta x)$ over
$P_J(F)\backslash G(F)$. Assuming absolute integrability on the smaller
subgroup's quotient, it proves integrability of $v$ on the rational quotient
and the identity

$$
 \int_{G(F)\backslash G(\mathbb A)^1}v(x)\,dx
 = \int_{P_J(F)\backslash G(\mathbb A)^1}u(x)\,dx.
$$

Both quotient measures come from `Measure.haar` on the norm-one group and
counting measure on the respective discrete subgroup. The proof identifies
membership in `parabolicNormOneSubgroup` for rational norm-one points,
lifts the rational coset representatives, proves invariance of the sum by
reindexing, and applies `EisensteinConstantTerm.unfold_discreteQuotientMeasure`.

`integral_intermediateDiagonal` applies this result to the geometric
summand. It uses `CutoffBoundsStatement`, transport of the standard data,
the character and test function hypotheses, and stability of the summation
set under the indicated right unipotent and twisted conjugation actions.
It assumes absolute integrability of the individual relative integrand.
Integrability of a combined sum alone would leave that hypothesis open.
