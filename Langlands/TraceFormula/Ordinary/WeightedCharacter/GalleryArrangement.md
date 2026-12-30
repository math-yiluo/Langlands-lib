# A common parameter map for the dynamic gallery of a split component

Let $G$ be connected reductive over a nonarchimedean local field and let $M$
be the centralizer of a cocharacter $\chi$ of $G$. For a finite root set $R$
in a real Euclidean space and a subspace $a$, `GalleryArrangement` concerns a
vertex assignment $J$ on the chambers and a continuous linear isomorphism $L$
from $a^*$ to the real valuation parameters of $M$.

For each pair of adjacent chambers $Q,S$ with normal $v$, the distances from
any base vertex indexed by a chamber are additive in one of the two orders
through $JQ,JS$. There is a dynamic rank-one wall between those targets such
that $p(v)=q(v)$ implies equality of the coordinates of $Lp,Lq$ on every
valuation class killed by the map from $M$ to the intermediate Levi. The wall
can be chosen independently of the two parameters and the base chamber.

`GalleryArrangementStatement` takes a split component $A$ of $M$ and an
identification $e$ of its real cocharacters with $a$. Suppose the induced
metric comes from a Weyl invariant metric on a maximal split torus of $G$ and
the nonzero restrictions of $R$ are exactly the relative root vectors of $A$
in $G$. Then such $J,L$ exist. Each chamber vertex is given by a cocharacter
with the chamber signs as in `RealizesChamber`, and $L$ satisfies the
uniformizer evaluation identity of `GalleryCoordinatesStatement`.

This combines the geometric description in `GalleryVerticesStatement` with
valuation kernel comparison. It supplies the distance and parameter hypotheses
for comparing intertwining operators along the gallery.
