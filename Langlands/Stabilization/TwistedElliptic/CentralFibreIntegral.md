# Testing fibre integration on a measurable set

`CentralSequence.integral_of_fibre_test` is an internal application of
`Global.WeilSiegel.IsInvariantOrbitSection.orbitProduct`. For homomorphisms
$j:K\to B$ and $p:B\to H$ with $j(K)=\ker p$, it suffices to check the
integration formula for the indicator of one measurable subset of $B$ of
finite positive mass. The test asks for the integral of any measurable
function on $H$ that vanishes off $p(B)$ and gives the $K$-mass of each
fibre of that set. The conclusion applies to any nonnegative measurable
function on $B$ and any function on $H$ satisfying the analogous fibre and
support conditions.

The proof expresses $p(B)$ as a countable union of compact images and
restricts the measure on $H$ to this measurable subgroup. The restriction
is invariant under right multiplication by $p(b)$. A measurable section
on the image gives a measurable family of fibre masses. Exactness and
right invariance on $K$ make these masses independent of the chosen lift.
Extending by zero gives the test function. Its integral is the mass of
the test set under the product parametrization, so `orbitProduct` gives
the full measure identity. Tonelli's theorem and the support condition
then give the asserted integral equality.
