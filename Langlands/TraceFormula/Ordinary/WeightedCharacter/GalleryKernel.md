# Wall agreement on the actual valuation kernel

Let $j:A\to M$ be the split component of a connected reductive group over a
nonarchimedean local field. Let $g:M\to H$ be a homomorphism to a second connected
reductive group. Suppose $e$ identifies the real cocharacters of $A$ with a
finite dimensional real inner product space $B$, with `GalleryMetric` for the
composite $g\circ j$. Assume that all relative root vectors for the composite
lie in $\mathbb Rv$.

`GalleryKernelStatement` uses a continuous linear equivalence $L$ from the real
dual of $B$ to the valuation parameters of $M$, normalized by evaluation at
cocharacters on the order-one uniformizer as in `GalleryCoordinatesStatement`.
If $p(v)=q(v)$, then $Lp$ and $Lq$ give the same real coordinate on every
valuation class of $M$ mapping to the identity in the valuation image of $H$.

This is the lattice consequence of `GalleryMetricStatement` and the finite
index part of `GalleryCoordinatesStatement`. For an intermediate Levi at a
chamber wall, it turns agreement on the normal into the restriction condition
used in comparing adjacent intertwining operators.
