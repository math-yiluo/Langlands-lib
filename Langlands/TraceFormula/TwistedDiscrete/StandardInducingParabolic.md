# Induction at a standard parabolic

`InducingParabolic.ofStandard` realizes the parabolic at an index of a
`StandardParabolicFamily` in the induction model of `ProperLevi`. It takes the
common group and compact data in `InductionData` and the Iwasawa property for
this index. The family specifies the actual parabolic, radical, Levi, split
component and their maps.

The construction combines the following internal results.

* `standardPresentation` gives the root presentation. The factor to the maximal
  split torus is monic because its composite into the group is monic. The
  relative Weyl group is finite by `IsConnectedReductive.finite_relativeWeylGroup`.
* The rational Levi retraction supplies a projection, and
  `parabolicRadical_isIso_subgroupMultiplication` gives the multiplication
  isomorphism for the radical of the family.
* `iwasawaCompatibleMeasureExistence` gives a Haar measure on the Levi compatible
  with the given compact and the Iwasawa formula.
* `ParabolicRootPresentation.rationalCharacters_free_finite` gives the lattice
  finiteness needed to choose a basis of the full real character parameter
  space after extending scalars. A normalized bump on its coordinate space
  gives a continuous nonnegative cutoff of integral one with compact support.

`ofStandard_isForm` identifies the resulting predicate with the original
square-integrable inducing form predicate. `ofStandard_boundaryRestriction`
expresses restriction as evaluation on the product of the embedded norm-one
Levi point and the compact argument. Neither formula depends on the choices of
projection, coordinate basis or cutoff.
