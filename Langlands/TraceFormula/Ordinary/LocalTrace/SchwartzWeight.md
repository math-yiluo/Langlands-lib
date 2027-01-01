# Polynomial change of the weight in a central Schwartz space

Let $G$ be a topological group admitting a compact open subgroup. Fix a
subgroup $Z$, a character $\zeta: Z\to\mathbb T$, positive real functions
$\Xi,\Psi$ and a nonnegative length function $\sigma$. Assume

$$\Xi(g)\leq C(1+\sigma(g))^d\Psi(g)$$

for $C\geq 0$ and $d\in\mathbb N$. The map `CentralSchwartz.changeWeight`
is the identity on functions from `CentralSchwartz Ξ σ Z ζ` to
`CentralSchwartz Ψ σ Z ζ`, continuous and complex linear.
`changeWeightEquiv` gives a continuous linear equivalence when a bound
of the same form holds in reverse, possibly with different constants
and degree. Both directions preserve every function value.

The proof uses the seminorms from `HarishChandraSchwartz.Basic` and the
topology in `TraceFormula.Ordinary.CentralTest`. For every real $r$,
`nu_le_of_polynomial` gives

$$\nu_{\Psi,r}(f)\leq C\nu_{\Xi,r+d}(f).$$

Multiply the pointwise reciprocal bound by the power of $1+\sigma$ and
take the supremum with the factor $|f(g)|$. This works for arbitrary
functions with extended nonnegative seminorms. For a test fixed on both
sides by a given compact open subgroup, it implies finiteness of the
target seminorms, with equivariance unchanged. The corresponding real
seminorm inequalities give continuity at that level. The universal
property of the locally convex inductive limit then gives continuity
on the full space.
