# Pullback of the central quotient kernel

The measure convention in `SLTwoGeometricExpansionStatement` is to use
the pushforward of group Haar measure in each quotient integral. This
module derives the resulting group formula from `Kernel` and the central
equivariance of the two tests.

For a normal subgroup $Z$ of a measurable group $H$, `integral_onQuotient_map`
uses `onQuotient_mk` to descend any measurable, $Z$-invariant complex
function. Its quotient function is measurable for the quotient sigma
algebra because the composite with the projection is the original function.
The pushforward integral thus equals the group integral.

Suppose $Z$ is central, the tests are measurable and transform by the same
unitary character in the convention of `IsEquivariant`. For left invariant
$\mu$ and quotient projection $p$, `kernel_diagonal_map` proves

$$
 K_{p_*\mu}(y,y)=\int_H f_1(x)\overline{f_2(y^{-1}xy)}\,d\mu(x).
$$

Indeed the characters cancel by `isEquivariant_kernelIntegrand`. Pulling
back and using $x=yu$ gives the formula. With measurable group operations
and sigma-finite $\mu$, `truncatedKernel_map` proves the analogous iterated
integral over $y$ when the cutoff is measurable and $Z$-invariant. The
inner integral is measurable by parameter integration, and conjugation by
$zy$ agrees with conjugation by $y$. These change-of-variables identities
use the total Bochner integral convention.

For $G=\mathrm{SL}_2(F)$ over a locally compact nontrivially normed
ultrametric field, take $Z$ equal to its center and $dg$ a Borel Haar
measure. Central matrices are scalar with scalar square one, so they lie
in the integral subgroup and preserve the Cartan cutoff. For continuous
equivariant tests with $f_1$ compactly supported,
`truncatedKernel_eq_groupTruncation` identifies the truncated quotient
kernel at any real $T$ with `groupTruncation`, the expression

$$
 \int_G\int_G f_1(x)\overline{f_2(y^{-1}xy)}u(y,T)\,dg(y)\,dg(x).
$$

The integrand is continuous by clopenness of the cutoff and supported in
the product of the topological support of $f_1$ and the compact cutoff set.
`integrable_groupDensity` therefore justifies Fubini. Second countability
and local compactness follow from the closed embedding into the matrix
space and the field topology. No Weyl integration formula enters this step.
