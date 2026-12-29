# Transport of the coinvariant torus

`factor_norm` gives the universal property needed for a geometric map $f$
from the full torus of $T$ to a commutative group scheme obtained by scalar
extension. Assume $f\theta=f$. The composite of $f$ with the difference
map is trivial by `difference_geom`. Cancelling the quotient map onto the
image of the difference shows that $f$ kills the whole image. This image
is the kernel of the norm as a subgroup functor, so `FpqcHomDescent`
factors $f$ through the norm.

For an isomorphism $t$ intertwining two twists, the second norm composed
with $t$ is invariant. `norm_factor` applies the preceding result and
`norm_iso` applies it again to the inverse of $t$. The two resulting maps
on the coinvariant tori are inverse because their composites become the
identity after precomposition with the corresponding quotient maps. This
is `norm_fac_inv` in the two directions.
