# Real dual coordinates for a split component

Let $H$ be a connected reductive group over a nonarchimedean local
field $F$, with split component $j:A\to H$. Let $e$ identify the real
cocharacter space $V(A)=\mathbb R\otimes_{\mathbb Z}X_*(A)$ linearly
with a finite-dimensional real normed space $B$.

`galleryLattice` sends $z\in X_*(A)$ to the valuation class of
$j(z(\varpi))$ in the actual valuation image $\Lambda_H$ written
additively. The section uses an order-one uniformizer $\varpi$.
`GalleryCoordinatesStatement` says this map is injective and its image
contains $n\Lambda_H$ for some positive integer $n$. There is a unique
continuous real linear equivalence $L$ from the continuous dual of $B$
to `GalleryParameter H` such that
$$
  \operatorname{galleryCoordinate}(j(z(\varpi))) (Lp)
       = p(e(1\otimes z)),
$$
where the argument on the left denotes its valuation class. These are
order coordinates. The factor $-\log q_F$ belongs to the exponential
in `rationalImageComplexCharacter`.

This comparison combines the split-component valuation lattice with
real scalar extension of the cocharacter lattice. It provides the
parameter change for gallery operators in Euclidean chamber coordinates.
