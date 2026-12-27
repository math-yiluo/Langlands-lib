# Algebraic inputs for strip covolumes of stable centralizers

`StableCovolumeReductionStatement` states an implication between three
Library propositions at the same universe level. It isolates the two
algebraic inputs for the covolume premise of `QuasiTamagawaReductionStatement`.

* `StableIdentityReductiveStatement` in `TorusResolutionSteps` asserts
  connected reductivity of the identity component of the stable centralizer
  for a quasi-semisimple rational twisted point over a field of characteristic
  zero. Only its number field specialization is needed here.
* `StableSplitComponentStatement` in `SplitMeasureInputs` asserts finite
  generation of rational characters of the stable centralizer over a number
  field and, for every split component, torsion kernel and finite-index
  image of character restriction.
* The conclusion `StableCovolumeStatement` in `QuasiTamagawaInputs` says that
  for every such point over a number field and every Haar measure on the
  adelic points of its stable centralizer \(I\), a real covolume exists in
  the sense of `IsCovolume`. In particular the value is positive, and for
  every lifted basis modulo torsion and every rational fundamental domain
  it is the order of the rational character torsion times the measure of
  the part of the domain in the corresponding logarithmic unit strip.

## Origin of the implication

This is an internal reduction. The multiplication description in
`StableCentralizer` and the isomorphism in `StableIdentityIsoProof` show
why a split component of \(I^\circ\) stays central in \(I\). The connected
restriction theorems and the second premise then give injectivity from the
real character dual of \(I^\circ\) to that of \(I\). Thus an adelic point of
\(I^\circ\) mapping to a norm-one point already has norm one.

The chart of `isLogChart_of_isSplitComponent`
(in the module `SplitMeasureReduction`) gives lifts of logarithmic coordinates
in the positive centre, hence in the image of \(I^\circ\). Removing the
lift preserves component classes, so compactness in `ComponentCompactProof`
passes to the quotient on norm-one groups. This permits a Weil integration
bound on a fundamental domain using finite norm-one covolume for the
connected group (`AdelicFiniteVolumeProof`). The strip computation of
`StripCovolume` then converts the bound to the stated normalization at
every Haar scale. The present module states this implication only.
