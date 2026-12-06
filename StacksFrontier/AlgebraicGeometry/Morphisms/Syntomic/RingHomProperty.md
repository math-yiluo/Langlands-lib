# Syntomic ring maps and affine-local syntomicity

Module `StacksFrontier.AlgebraicGeometry.Morphisms.Syntomic.RingHomProperty`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

The file relates the pointwise definition of syntomicity for schemes to Mathlib’s framework for scheme properties defined by ring maps.

`RingHom.Syntomic` means that a homomorphism of commutative rings gives a syntomic algebra for the algebra structure induced by that homomorphism. `RingHom.syntomic_propertyIsLocal` establishes locality in Mathlib’s sense, including preservation by simultaneous principal localization and descent from principal localizations whose defining elements generate the unit ideal. Further lemmas give invariance under ring isomorphisms and syntomicity of identities.

`AlgebraicGeometry.Syntomic.hasRingHomProperty` identifies scheme syntomicity with the affine-local property attached to `RingHom.Syntomic`. The file also supplies Zariski locality on both source and target and preservation under postcomposition with open immersions.

For descent on a principal cover, the proof descends flatness and the local complete intersection condition separately, using a finite subcover for the latter. For the scheme instance, it first matches the pointwise affine witnesses with the local closure of the ring-map property, then uses ring-map locality to identify that closure with syntomicity itself.

The ring-map locality statements use commutative rings in a common universe. The module docstring also announces stability under base change; the file does not hold that result.

Reference is Tag 01UD.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Morphisms/Syntomic/RingHomProperty.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 17 declarations of the source file 15 are kept. The 2 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.instRespectsSchemeSyntomicIsOpenImmersion`, `RingHom.syntomic_isStableUnderBaseChange`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
