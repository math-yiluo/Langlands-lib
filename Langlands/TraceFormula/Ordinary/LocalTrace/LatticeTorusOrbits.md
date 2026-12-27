# The orbit measure for lattice twists

This is the free lattice case of the construction `DiscreteOrbits` from
`RGroupFactor`, applied to the Fourier identity of `LatticeCentralTrace`.
Let $T$ be a type of labels and $A=(S^1)^J$. Take the additive copy of $A$
as twist group and give it the measurable structure of $A$.
`orbits` has base points $(t,1)$ and action $z\cdot(t,w)=(t,zw)$ on
$T\times A$. The action respects addition of twists. `twist_fixes_iff`
proves freeness, and `twist_base_bijective` shows that these base points
give exactly one representative per orbit. The extended R-group in this
abelian model is trivial. Thus both the centralizer and the stabilizer
have order one. For a measure $\nu$ on $A$, `orbitMeasure_eq` gives
\[
 d\rho=\sum_{t\in T}(z\mapsto(t,z))_*\nu.
\]

Suppose $J$ is finite and the parameter space has the Borel measurable
structure of the product topology. For a continuous complex function $h$
with integrable restrictions $h_t$ to the orbits and
$\sum_t\int |h_t|\,d\nu<\infty$, `integrate_orbits` proves integrability
for $\rho$ and the unordered sum identity
\[
 \int h\,d\rho=\sum_t\int h_t\,d\nu.
\]
Continuity supplies measurability on the whole space. The nonnegative
integral of the norm splits over the sum of measures, and the individual
integrals are the given finite real integrals of norms. Their summability
gives finiteness without a countability hypothesis on $T$. The Bochner
integral formula for sums of measures then gives the identity.

In `integral_density`, take a compact abelian topological group $G$, closed
subgroup $Z$, continuous character $\zeta$ of $Z$, and $T$ the continuous
unitary extensions to $G$. This label space is discrete by compactness.
For two lattice tests, the density is jointly continuous because it is
continuous in the twist for each label. With weakly regular left invariant
probability on $G/Z$ and left invariant probability $\nu$ on $A$, compactness
of $A$ gives integrability on each orbit. The absolute bound and sum identity
from `LatticeCentralTrace` now give integrability on the full parameter
space and equality of the integral with `geometric`.
