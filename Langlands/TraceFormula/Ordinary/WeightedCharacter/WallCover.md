# A common compact subgroup for gallery walls

Let $G$ be connected reductive over a nonarchimedean local field $F$.
For a cocharacter $\chi$ write $H=Z_G(\chi)$ for the parameter Levi.
The condition `GalleryCompact` on an open subgroup $K$ of $G(F)$ has two
parts.

* For every cocharacter $\psi$ with $H\subseteq Z_G(\psi)$ there is
  `OppositeCompact` data with ambient subgroup $K$. In particular the two
  opposite parabolics give Iwasawa decompositions and both Levi projections
  preserve membership in $K$ on their respective parabolics.
* At every directed rank-one gallery wall with parameter Levi $H$,
  let $L$ be the intermediate Levi and $Q$ the inner source parabolic
  of $L$. There is a compact subgroup $D$ of $L(F)$ whose image lies
  in $K$ and for which $L(F)=Q(F)D$. This is `Wall.Cover`.

`WallCoverStatement` asserts that such a compact open $K$ exists for
every $\chi$. More generally, if a maximal split torus $S$ of $G$ is
contained in $H$, any $K$ satisfying `AdaptedAtTorus` for $S$ has
`GalleryCompact` for $\chi$.

This is a consequence of the common torus compact in
`AdaptedCompactStatement` and the geometry of `DynamicRankOneWall`.
The role of the outer radical inclusion is to make the projection to
$L(F)$ preserve the upper source parabolic. This gives the inner
Iwasawa hypothesis used in `WallCompactStatement` simultaneously for
all walls of the given Levi.
