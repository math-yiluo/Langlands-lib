# Transport of dualizing complexes between localization models

Module `StacksFrontier.RingTheory.Dualizing.LocalizationTransport`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`isDualizingComplex_extendScalars_of_isLocalization` expresses preservation of a dualizing complex over a Noetherian base by exact scalar extension to a chosen localization. `isDualizingComplex_of_ringEquiv` specializes this transport to a ring equivalence. Both use `derivedExtensionScalarsIsoExtendScalars`, which identifies derived scalar extension along a map with exact scalar extension with the functor induced degreewise.

For a commutative `A`-algebra `B` realizing localization away from `g`, assume `B` Noetherian and take the exact scalar-extension functors to `B` and the standard `A_g`. If the extension of `K ∈ D(A)` to `B` is dualizing, `isDualizingComplex_extendScalars_localizationAway` transfers the assertion to its extension to `A_g`, and `isDualizingComplex_localizationAway_of_extendScalars` expresses it for the derived localization-away functor. Transport uses the unique localization algebra equivalence and `extendScalarsCompMapDerivedCategoryIso`, which descends composition of exact scalar-extension functors termwise to derived categories. The comparison works without assuming `K` itself dualizing over `A`.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Dualizing/LocalizationTransport.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
