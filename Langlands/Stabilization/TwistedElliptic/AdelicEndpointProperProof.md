# Properness of the adelic endpoint

`adelicEndpointProper` proves `AdelicEndpointProperStatement` for every
rational quasi-semisimple point $p$ and every coset measure satisfying
`IsCosetTamagawa`. It applies to any choice of endpoint function satisfying
the defining equations on the cosets.

`finiteTwistedEndpoint` constructs the finite scheme morphism for the
enlargement attached to any resolution. Its formula on representatives
uses the inverse of the image of $x$ in the enlarged group, so it gives
exactly $x^{-1}p\theta(x)$ on the left coset represented by $x$.

The implication `adelicEndpoint_of_finite` identifies the measured coset
space with the adelic points of that quotient and identifies the given
function with the map induced by the finite morphism. Finiteness gives
properness of the scheme morphism. The adelic properness theorem and the
topological comparison in that implication give properness for the topology
of the specified measure. This step does not require split regularity or
ellipticity.
