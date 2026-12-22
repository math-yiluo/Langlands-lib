# Vanishing for one Levi tuple

This is the step from (9.4) to a single inner sum after interchanging
the two indices of (9.2) in Arthur, *A stable trace formula I. General
expansions*, §9, pp. 115–119 and 126–129. Both the geometric and spectral
arguments use it. The statement separates the real support condition on
$e_R^{G^*}(L)$ from the construction of that coefficient.

## Data for a tuple

`IntermediateLevi` is an inclusion of a rational Levi $L_i$ in $G^*$
through which the given Levi inclusion of $R$ factors as a Levi.
`Localizes` identifies its base change with the Levi in the local
transfer by the localization of the quasi-split component. A `PlacedTuple`
contains one such rational Levi per place. Its other fields are inputs
from the dual group, endoscopic parameterization and arithmetic.

* In the real model $E=\mathfrak a_R^*$, `U` and `W i` model
  $\mathfrak a_{G^*}^*$ and $\mathfrak a_{L_i}^*$. `Active` is
  bijectivity of the diagonal map from $E/U$ to the product of the
  $E/W_i$. This is dual to the isomorphism on p. 116. A singleton
  set of places is allowed.
* `A` and `B` are the [placed centres](LeviObstruction.md) of the
  preimages in the simply connected group and of the ordinary dual
  Levis, with the [cover map](LiftOrbits.md) between them. Their based
  actions factor through the same finite quotient `q`. `LeviDirections`
  gives the real identifications by specifying the image and preimages
  of the three spaces of directions in each torus. `arith` gives the
  arithmetic inputs for the smallest Levi on the simply connected side.
* `mark` identifies all parameters with the full global coset at `s`.
  `coord` expresses the ambient quotient torus in the common parameter
  group `T`, and `position` fixes these coordinates on the coset.
  `project` takes each parameter to its local cosets for the images of
  the decomposition groups. `Fibre` uses equality of these projections,
  with no identification of points by abstract isomorphism of groups.
* `Transfers` supplies one [family of restrictions](OrbitCancellation.md)
  for each tuple in the image. The local Levi is the indicated base
  change. The comparison law takes as shift the image of the projected
  representative of (9.3) in the quotient torus. It requires the
  component characters and comparison data only under local
  correspondence. `Forms` assigns a stable linear form to each such
  fibre, independent of the global parameter within the fibre. `term`
  evaluates that form at the modified constant term.

## Conclusion

For $R$ without global correspondence and an active tuple,
`TupleVanishingStatement` gives finiteness of (9.3), the homomorphism
into `T` with its formula on representatives, and zero sum of `term`
over any finite parameter set closed under these translations. The
same homomorphism works for all the stable forms and all tests. The
finite set can be chosen simultaneously for all tuples as in
[OrbitClosure](OrbitClosure.md).
