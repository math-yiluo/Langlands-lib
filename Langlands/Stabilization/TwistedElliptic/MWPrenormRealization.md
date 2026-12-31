# The MW map from ordinary prenorms

`MWPrenormRealizationStatement` is an internal formulation of the
stable-class map and rational realization studied in `MWAssociation` and
`MWRealization`. It separates the comparison with special pairs from
any existence assertion for special prenorms. Its inputs and comparison
are expressed using `MW.parameter`, which assigns a parameter class to
an `LPair` once `MWAssociationStatement` is given.

The assertion includes `PrenormStatement` and `PrenormExistenceStatement`
for ordinary prenorms over characteristic-zero fields, together with
`MWAssociationStatement`. Over a number field it requires at least one
frame in each quasi-split chart. For every connected reductive group,
twisting automorphism, twisted inner form in the chart and choice of frame
$A$, it requires a map $\chi$ from rational quasi-semisimple stable
classes to `MW.Stab A D` with the following properties.

* For every representative $r$ and every prenorm $X$ of $r$, the image
  of the class of $r$ is `MW.parameter h A X`. This property determines
  $\chi$ uniquely.
* For every witness `H` of `MW.Inputs`, this map equals `MW.chi hG H A D`.
  The assertion does not require such a witness to exist.
* The map is injective. If the base point of an admissible pair $Y$ is a
  special prenorm of $r$, the image of the class of $r$ is the parameter
  of the special `LPair` chosen at that base point by `Y.base.special`.
  With `H` given this parameter is `MW.ofPair H A Y`, by proof
  irrelevance and the definitions.
* If the group is quasi-split and the twisting automorphism is
  geometrically inner, every positive representative has a rational
  realization in the sense of `MW.Realizes`, and $\chi$ is bijective.

The ordinary prenorm comparison is the relation used in
`MW.onPoint_eq`. The special comparison uses the common-point
uniqueness of special pairs, while realization uses the four geometric
conditions of `MW.Lifting`. `MWRealizationStatement` additionally asks
for an inhabitant of `MW.Inputs`, which includes the full
`SpecialPrenormStatement` over characteristic-zero fields.
