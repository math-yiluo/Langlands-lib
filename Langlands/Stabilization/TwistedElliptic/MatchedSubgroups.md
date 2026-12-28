# Subgroups and lifts under matching

These are the subgroup calculations for `TestIso.Matches` from `TestMatching`.
They extend the local arguments of `AlignedSubgroups` to the geometric
identification of pairs used in the comparison of Labesse IV.2.1.
`TestIso.Square` expresses commutation with the indicated group maps on
every test scheme over the geometric adeles. It implies `Identifies` by
surjectivity and injectivity of the two test isomorphisms.

* With `Identifies` for the original subgroups, membership in the enlarged
  stable subgroup agrees for matching points. One checks this after a local
  decomposition of the source point, using `HasPart.stable_iff` on each side
  and descent for closed subgroup inclusions.
* A square on the original tori gives preservation of membership in the
  enlarged torus by the same argument. With a square for the quotient maps,
  the quotient coordinates correspond. This follows by applying
  `HasPart.quotient` to the two local torus parts and canceling the cover.
* Commutation with points from the original group transfers by the
  equivalence on points after local decomposition. Decomposing the point
  tested for commutation on the target and using surjectivity then gives
  preservation of centrality. For the centralizer of the enlarged stable
  subgroup one also uses `Identifies` to test only stable parts.
* `Matches.lifted` transports a witness to `LiftedConjugation` on its
  original cover, applying the cover isomorphism to the local conjugator.
  A commuting square gives matching projections. The hypothesis on the
  two subgroup functors transfers the residual membership condition,
  and naturality transports the conjugation equation itself.
