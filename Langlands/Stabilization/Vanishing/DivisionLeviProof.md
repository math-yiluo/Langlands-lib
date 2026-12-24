# Proof of the missing Levi for the units of a division algebra

`Langlands.Stabilization.Vanishing.divisionLevi` proves `DivisionLeviStatement` of
[DivisionLevi](DivisionLevi.md): if every component of a multiple group $M$ over a field
$K$ of characteristic zero is isomorphic to $\mathrm{GL}_1(D)$, where $D$ has a finite
basis, every nonzero element of $D$ is a unit and $D$ is not commutative, then no
commutative group scheme $R$ mapping to the quasi-split component of a quasi-split inner
twist $t$ satisfies `HasTransport t r`.

## Auxiliary results

* `range_eq_top_of_isParabolic_units`. Let $G\cong\mathrm{GL}_1(D)$ be connected
  reductive and $p\colon P\to G$ a parabolic subgroup over $K$. By the Library theorem
  `ParabolicDynamicProof.exists_dynamicPresentation_of_isParabolicSubgroup`, the range of
  $p$ is the dynamic parabolic $P(\chi)$ of a cocharacter $\chi\colon\mathbb G_m\to G$
  defined over $K$. The composite of $\chi$ with the isomorphism to $\mathrm{GL}_1(D)$
  is a homomorphism from a split torus, hence central by
  `FiniteAlgebraUnits.isCentral_of_isSplitTorus`; centrality is transported back along
  the isomorphism by `IsCentral.comp_iso`. A central cocharacter has full centralizer
  (`Dynamic.centralizer_eq_top_of_isCentral`), so its parabolic is the whole group
  (`Dynamic.parabolic_eq_top_of_centralizer`). Thus $p$ has all points.
* `levi_points_surjective`. Let $G$ be connected reductive over $K$, $p\colon P\to G$ a
  closed subgroup with all points, and $l\colon N\to P$ a rational Levi subgroup with
  unipotent radical $r\colon U\to P$. The composite $r\circ p$ is a smooth connected
  unipotent closed subgroup of $G$. It is normal: a conjugating point of $G$ is the image
  of a point of $P$, and $U$ is normal in $P$. By
  `IsConnectedReductive.hasTrivialUnipotentRadical` its range is trivial. Writing a point
  of $P$ as $l(x)\,r(u)$ through the multiplication isomorphism, its image in $G$ is
  $p(l(x))$. Hence every point of $G$, on every test scheme, factors through $l\circ p$.
* `exists_units_ne_of_noncomm`. If $x,y\in D$ do not commute, they are nonzero, hence
  units. Their images under $D\to L\otimes_K D$ for a field extension $L$ are units that
  do not commute, because this map is injective
  (`Algebra.TensorProduct.includeRight_injective`; $D$ is flat over the field $K$).

## The main argument

Suppose `HasTransport t r`. Then there are a component $j$, a frame $h$ in the class of
$t$, and a rational Levi subgroup $n\colon N\to G_j$ of a rational parabolic
$p\colon P\to G_j$ such that, over every test scheme with a point of the algebraic
closure, the points of $N$ are exactly the images under $h$ of the points of $R$. By the
first two results, every point of $G_j$ with values in the algebraic closure
$\bar K$ is a point of $N$, hence the image of a point of $R$ under the multiplicative
map $(h.\psi)$ composed with $r$. Points of the commutative group scheme $R$ commute
(`Hom.commMonoid`), so all $\bar K$-points of $G_j$ commute. Through the isomorphism
with $\mathrm{GL}_1(D)$ and `FiniteAlgebraUnits.affinePointsEquiv`, these points are
the units of $\bar K\otimes_K D$, which contain two noncommuting units by the third
result. This contradiction proves the statement.
