# The stabilizer torus in an adelic pair

For a torus resolution `R` and an adelic pair `P`, the maps `P.s` and `P.t`
embed the intersection torus `P.S` into the enlarged ambient group `P.H`.
`AdelicPair.stableTorusInclusion` factors this composite through the enlarged
stabilizer `P.a`. The factorization comes from `stable_torus_range` and the
monomorphism `P.a`. Its composite with `P.a` is `P.s ≫ P.t`.

## Centralizers and maximality

The following arguments are consequences of the defining conditions in
`TorusResolution` and `AdelicCosets`. They apply to points on arbitrary test
schemes over the field.

* For each simply connected cover, pull back the centralizer of the image of
  its chosen maximal torus. The closed embeddings after the covering map
  reflect commutation. `IsCentralIsogeny.torusCentralizer_comap` then reduces
  the pullback to the centralizer of the original torus, which is the torus
  by `maximalTorusCentralizer`.
* Both cover tori map into the enlarged ambient torus by the comparison
  squares. Thus the latter centralizes both images. In particular, if a point
  of the stable cover maps into the ambient cover torus under `R.lift`, its
  projection centralizes the image of the stable cover torus. The pullback
  calculation puts it in the stable cover torus. The converse follows from
  `R.f_spec`. This gives `cover_torus_preimage`.
* Inside the enlarged stabilizer the centralizer of the image of the stable
  cover torus lies in `P.S`. Indeed, fppf locally write a given point as an
  auxiliary central point times the image of a point of the original group.
  `HasPart.stable_iff` and `HasPart.commute_iff` put the latter point in the
  toral centralizer occurring in `R.contains`, hence in `R.t`.
  `HasPart.toral_iff` puts the enlarged point in `P.t`. The intersection
  property gives membership in `P.S`, which descends along the cover.
* Any larger torus in the enlarged stabilizer centralizes the same image,
  since this image is already in `P.S`. Equality of the ranges of the two
  embeddings makes the comparison an isomorphism. This proves
  `stable_torus_maximal` and `maximal_stableTorusInclusion`.

## Lifted conjugation on torus points

Over a number field, `stable_fixes_torus` and `ambient_fixes_torus` assume
`LiftedConjugationStatement`. Use the existence part of the action law to
obtain a local conjugator. The given torus point centralizes the projected
cover torus, as does the allowed error in the local lift. In the stable case
the error centralizes the whole enlarged stabilizer. In the ambient case it
is central. Thus the conjugator projects into the centralizer, so lies in the
cover torus by the first calculation. Commutativity on this torus makes the
same local witness exhibit lifted conjugation with unchanged argument. This
is the general argument of `LiftedConjugation.IsAction.fixes_torus`.
