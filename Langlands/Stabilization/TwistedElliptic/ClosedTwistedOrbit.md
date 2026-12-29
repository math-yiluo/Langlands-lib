# Closedness of a twisted orbit

`EndpointOrbit.closed_delta` works over an algebraically closed field. Suppose
that an automorphism $\sigma$ of a connected reductive group $G$ preserves the
subgroup functors of a Borel pair $T\subset B$. Then the scheme map

$$\delta_\sigma:G\longrightarrow G,\qquad g\longmapsto g\sigma(g)^{-1}$$

has closed image. The conclusion concerns all scheme points of the image.
`action` also realizes $g\cdot y=g y\sigma(g)^{-1}$ as a scheme action,
allowing restriction along any group homomorphism.

## The orbit in the Borel subgroup

`restrict_iso` compares two representations of the same subgroup functor.
It gives automorphisms of $B$ and $T$ compatible with $\sigma$. The inclusion
of $B$ is monic, so these automorphisms are compatible with $T\to B$ as well.
The torus is maximal in $B$ because its composite into $G$ is maximal there.

`solvable_closed` uses `exists_isClosed_twistedOrbit_of_solvable` from
`TwistedClassBorelOrbit`. This gives a closed subset of $B$ whose rational
points are exactly the twisted orbit. Its inverse image under the twisted
orbit map contains all closed points and hence is the whole source by the
Jacobson property. The closure of the image therefore lies in the given
closed set. Every rational point in this closure lifts to the source, so
`CentralizerProduct.isClosed_range_of_rational_closure_points` gives closedness
of the actual image. The closed immersion $B\to G$ preserves closedness.

## Passage to the ambient group

`induce` works for any parabolic $P$ with closed restricted image. Let
$q:G\to G/P$ be the smooth surjective quotient with the prescribed fibers.
The image of $(\delta_\sigma,q)$ pulls back along $1_G\times q$ to the
inverse image of $\delta_\sigma(P)$ under

$$(y,w)\longmapsto w^{-1}y\sigma(w).$$

Indeed, a lift $x$ with $q(x)=q(w)$ has $w^{-1}x$ in $P$, and substituting
$y=\delta_\sigma(x)$ gives $\delta_\sigma(w^{-1}x)$. Conversely a lift $v$
in $P$ gives $x=wv$. These calculations hold on every test scheme.
`preimage_range_le` uses the universal pullback to pass from these lifting
identities to inclusions of underlying subsets. `closed_pair` then descends
closedness along the open surjection $1_G\times q$.

Finally $G/P$ is proper, so projection to $G$ takes the paired image to a
closed set. Applying this with $P=B$ proves the assertion. The argument
uses preservation of the Borel pair directly and requires no power of
$\sigma$ to be inner.
