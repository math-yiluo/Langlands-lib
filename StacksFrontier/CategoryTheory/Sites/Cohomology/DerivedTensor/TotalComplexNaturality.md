# Naturality of the K-flat comparison for total tensor complexes

Module `StacksFrontier.CategoryTheory.Sites.Cohomology.DerivedTensor.TotalComplexNaturality`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

On a ringed site with all universes equal, with the sheafification, additivity, totalization and derived-category hypotheses, take the canonical derived tensor product `canonicalDerivedTensorProduct`. For a K-flat first complex A, its left comparison composed with `tensorTotalIsoTensorComplex` identifies `Q A ⊗^L Q B` with the total tensor complex for an arbitrary B. `comparisonLeft_tensorTotal_naturality_right` gives the naturality of this identification in B, with no K-flatness of either endpoint; `comparisonLeft_tensorTotal_naturality_left` gives it in the first variable, where both endpoints must be K-flat. Each is the `comparisonLeft_naturality` field at an identity in one slot, combined with the naturality of `tensorTotalIsoTensorComplex`. Consequently, `isIso_Q_map_tensorTotalMap_right`: if A is K-flat and `Q g` is invertible, then `Q (tensorTotalMap (𝟙 A) g)` is invertible; and `isIso_Q_map_tensorTotalMap_left`: for K-flat A, A₀ and c : A ⟶ A₀ with `Q c` invertible, `Q (tensorTotalMap c (𝟙 Z))` is invertible for every Z.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedTensor/TotalComplexNaturality.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
