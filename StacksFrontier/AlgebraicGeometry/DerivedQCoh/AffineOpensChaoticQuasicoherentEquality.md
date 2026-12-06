# Chaotic affine quasi-coherence and the right adjoint to derived pushforward

Module `StacksFrontier.AlgebraicGeometry.DerivedQCoh.AffineOpensChaoticQuasicoherentEquality`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

On the chaotic site of affine opens of a scheme, `Scheme.imageOfLE_eq_isQuasicoherentOnSite_affineChaotic` identifies the image class of Zariski quasi-coherent modules with the intrinsic quasi-coherence condition. The reverse inclusion to the known cartesian restriction result, `Scheme.isQuasicoherentOnSite_le_imageOfLE_affineChaotic`, uses that a chaotically quasi-coherent module is a cartesian presheaf of modules on the affine opens, hence a sheaf for the affine Zariski topology, and that this sheaf is quasi-coherent for the Zariski topology on the affine site. The equality yields `Scheme.imageOfLEQcohCohomologyEquivalence` and, after composing with the comparison from the scheme, `Scheme.quasicoherentDerivedQcohCohomologyEquivalence`.

`exists_generating_family_quasiCoherentDerivedCategory` transports a generating family indexed by a `Type u` from the chaotic affine site to the quasi-coherent derived category of an arbitrary scheme, with no hypothesis, in the locally small model. It detects each nonzero object by a nonzero map from a generator, and a map from a generator to a countable coproduct factors through a coproduct of generators mapping to the corresponding summands.

For a quasi-compact quasi-separated morphism `f : X ⟶ Y` with `Y` quasi-compact, `isLeftAdjoint_qcqsQuasiCoherentDerivedPushforward` (Tag 0A9E) proves that derived pushforward on the quasi-coherent derived categories has a right adjoint. The generating family supplies the representability input; preservation of quasi-coherent cohomology and compatibility of derived pushforward with direct sums supply the other ingredients. The result is existence of the adjoint, not a formula for it on objects.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0A9E](https://stacks.math.columbia.edu/tag/0A9E) | `isLeftAdjoint_qcqsQuasiCoherentDerivedPushforward` | for a quasi-compact quasi-separated morphism with quasi-compact target |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/DerivedQCoh/AffineOpensChaoticQuasicoherentEquality.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
