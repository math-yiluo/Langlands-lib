# The unfolded geometric expression for SL₂

Let $G=\mathrm{SL}_2(F)$ for an ultrametric normed field. For two complex
tests on $G$, `ellipticDensity` is

$$
 e(x,y)=f_1(x)\overline{f_2(y^{-1}xy)}.
$$

`ellipticTruncation` integrates $e(x,y)u(y,T)$ on the elliptic set times
$G$, with the restricted measure in the first variable. This inserts the
Cartan cutoff of `SLTwoTruncation` into `ellipticTerm` of `SLTwoGeometric`.
Assume a sigma-finite Borel measure $dg$ on $G$ and integrability of $e$ for
that product measure. Then `ellipticTruncation_tendsto` gives integrability
at every lattice parameter and convergence to `ellipticTerm` along the
regular region filter. Indeed, each cutoff restricts the second variable
to a measurable set and the new integrands are bounded in norm by $|e|$.
For fixed $y$ eventual inclusion of the singleton $\{y\}$ follows from
`eventually_subset_truncationSet` and the dependence of the Cartan bound
on $|T|$. Dominated convergence gives the limit and Fubini gives its
iterated integral formula.

`unfoldedGeometric` adds half of `splitTruncation` to `ellipticTruncation`,
using the same relative Weyl factor as `geometricSide`. With the additional
field, measure, height lattice, uniqueness and absolute convergence
hypotheses of `SLTwoSplitTerm`, `unfoldedGeometric_hasConstantTerm`
identifies the constant term with `geometricSide` for $0<\delta\le2$.
The proof uses a constant polynomial for the elliptic limit and combines
it with `splitTruncation_hasConstantTerm` by linearity.

`geometricSide_of_unfolding` applies this calculation to `localDistribution`
with the same central quotient measure in both slots. Its unfolding
hypothesis is equality of `truncatedKernel` with `unfoldedGeometric` for
all sufficiently large lattice parameters in the regular region. Eventual
equality transfers the asymptotic, and `regionFilter_eq_one` allows the
uniqueness hypothesis at parameter one to select its constant. This
conditional reduction leaves the unfolding identity and the absolute
integrability of the elliptic density and the two split densities as
hypotheses.
