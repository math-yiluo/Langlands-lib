# Local ring properties on schemes

Module `StacksFrontier.AlgebraicGeometry.Properties.LocalRingProperty`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`CommRing.PropertyIsLocal P` has two fields: `localizationAwayPreserves` means that P(R) implies P(S) for any realization S of R[1/f]; `ofLocalizationSpan` means that P(R) follows from P(R[1/fᵢ]) for a finite family (fᵢ) generating the unit ideal. The descent field uses the canonical `Localization.Away` rings.

`AlgebraicGeometry.IsLocally P X` says that each x ∈ X belongs to an affine open U with P(Γ(X,U)). The definition does not assume that P is local and does not say that P holds on every affine open. Here P is a predicate on commutative rings in one universe, not a property of ring homomorphisms.

The module docstring also announces that finite type over ℤ, the Noetherian Cohen–Macaulay condition and the Noetherian regular condition are local, and a criterion for reducedness; none of these is in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [01OP](https://stacks.math.columbia.edu/tag/01OP) | `PropertyIsLocal` |  |
| [01OQ](https://stacks.math.columbia.edu/tag/01OQ) | `IsLocally` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Properties/LocalRingProperty.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 14 declarations of the source file 5 are kept. The 9 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.isReduced_iff_isLocally_isReduced`, `CommRing.exists_away_prime_ringEquiv`, `CommRing.finiteType_int_isLocal`, `CommRing.finiteType_int_transfer_algebra`, `CommRing.isCohenMacaulayLocalRingPropForm_iff_of_ringEquiv`, `CommRing.isNoetherianCohenMacaulayRing_propertyIsLocal`, `CommRing.isRegularRing_propertyIsLocal`, `CommRing.localRingDepth_eq_of_ringEquiv`, `CommRing.localRingDepth_le_of_ringEquiv`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
