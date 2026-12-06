# Derived pushforward on quasi-coherent modules along an affine morphism

Module `StacksFrontier.AlgebraicGeometry.QuasiCoherent.Coherator.AffineDerivedPushforward`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For an affine morphism f : X → Y, pushforward on quasi-coherent modules is exact: it preserves finite limits as a right adjoint (`quasicoherentPushforward_preservesFiniteLimits`, which needs only f quasi-compact and quasi-separated) and epimorphisms (`quasicoherentPushforward_preservesEpimorphisms`), hence finite colimits. So it induces a functor `D(QCoh(𝒪_X)) ⥤ D(QCoh(𝒪_Y))` by application to complexes. Separately, `derivedQuasicoherentPushforward` is the restriction of the unbounded derived direct image Rf_* to `D_QCoh(𝒪_X) ⥤ D_QCoh(𝒪_Y)`; it exists because Rf_* preserves quasi-coherent cohomology for affine f (part (1) of Tag 08D5).

`isIso_whiskerLeft_derivedPushforwardUnit`: the comparison f_* ⟶ Rf_* is invertible on every complex of quasi-coherent modules (Tag 0G9N for affine f). Lifting through the localization, `mapDerivedCategoryQuasicoherentPushforwardCompιIso` identifies the induced functor followed by the derived inclusion into D(𝒪_Y) with the derived inclusion followed by Rf_*. As D_QCoh(𝒪_Y) → D(𝒪_Y) is fully faithful, this gives `derivedQuasicoherentComparisonSquare`: the comparison functors D(QCoh) → D_QCoh of Tag 06VT carry the induced functor to `derivedQuasicoherentPushforward` (the commuting square of Tag 08D7).

For φ : R → S, `affinePushforwardTildeEquivIso` says that pushforward along Spec φ on quasi-coherent modules corresponds under `tildeEquiv` to restriction of scalars along φ, and `derivedAffinePushforwardTildeEquivIso` is its derived form. `derivedTildeCompIso_of_comparisonSquare` shows that any functor P : D_QCoh(𝒪_{Spec S}) ⥤ D_QCoh(𝒪_{Spec R}) satisfying the square of Tag 08D7 has `derivedTilde S ⋙ P` isomorphic to derived restriction of scalars followed by `derivedTilde R`. Applied to `derivedQuasicoherentPushforward` with the square above, this is `derivedTildeCompDerivedQuasicoherentPushforwardIso` (Tags 0DJK and 0A9F). Only affine morphisms are treated, not the general quasi-compact quasi-separated case. The module docstring also announces that the induced functor is a total right derived functor of f_* (the first assertion of Tag 08D7), which is not in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [08D7](https://stacks.math.columbia.edu/tag/08D7) | `derivedQuasicoherentComparisonSquare` | the commuting square |
| [0DJK](https://stacks.math.columbia.edu/tag/0DJK) | `derivedTildeCompDerivedQuasicoherentPushforwardIso` |  |
| [0A9F](https://stacks.math.columbia.edu/tag/0A9F) | `derivedTildeCompDerivedQuasicoherentPushforwardIso` | Rf_* is derived restriction of scalars |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/QuasiCoherent/Coherator/AffineDerivedPushforward.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 13 declarations of the source file 12 are kept. The 1 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.isRightDerivedFunctor_quasicoherentPushforward_mapDerivedCategory`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
