# Dimension duality with the dual of a vector bundle

Module `StacksFrontier.AlgebraicGeometry.Curves.VanishingResults.DualizingDimensionDualityBundle`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `X` be proper over a field `k` and of dimension at most one. For `E` finite locally free of constant rank, `finrank_cohomologyOverField_zero_dualTensorDualizingSheafOverField_eq_one` gives `dim_k H⁰(X, E^∨ ⊗ ω_X) = dim_k H¹(X, E)`, where `ω_X = H^{−1}(f^×(𝒪_{Spec k}))` is the dualizing sheaf. The finite locally free dual identifies `E^∨ ⊗ ω_X` with the sheaf `𝓗om(E, ω_X)`, whose global sections are `Hom(E, ω_X)`, and the `k`-linear form of clause (5) of Tag 0BS2 identifies the dimension of that space with that of `H¹(X, E)`. No Gorenstein, equidimensionality, smoothness or integrality hypothesis is imposed.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Curves/VanishingResults/DualizingDimensionDualityBundle.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
