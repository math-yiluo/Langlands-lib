# Restriction of a Weyl invariant metric to a split torus

Let $H$ be a connected reductive group over a field $F$, let $A$ be a split torus
and let $j:A\to H$ be a homomorphism. Fix a linear isomorphism $e$ from the real
cocharacter space of $A$ to a finite dimensional real inner product space $B$.
`GalleryMetric j e` means that $j$ factors through a maximal split torus $T$ of
$H$ and that the inner product given by $e$ is the pullback of some Weyl invariant
inner product on the real cocharacter space of $T$ along this factorization.

`GalleryMetricStatement` assumes `GalleryMetric j e`. Suppose that the vectors in
$B$ representing the relative roots of $j$ by inner product all belong to
$\mathbb Rv$. If a real cocharacter $z$ of $A$ pairs to zero with the restriction
of every rational character of $H$, then $ez\in\mathbb Rv$. The statement also
allows the relative root set to be empty and $v$ to vanish.

This is a geometric consequence of the description of the rational character
annihilator by relative coroots and Weyl reflections. In the chamber application
$H$ is the intermediate Levi at a wall. The result identifies the possible
directions of its character kernel with vectors normal to that wall.
