# Euler characteristics of the structure and dualizing sheaves

Module `StacksFrontier.AlgebraicGeometry.Curves.VanishingResults.DualizingEulerCharacteristic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Naturality of a first-cohomology duality pairing `Hom(F, ω) ≅ Hom_k(H¹(X, F), k)` implies compatibility with multiplication by scalars: a scalar multiple of a map `F → ω` is precomposition with a scalar multiple of the identity, and `H¹(X, a • 𝟙)` is multiplication by `a`. The theorem `FirstCohomologyDuality.dual_smul` proves this, and `FirstCohomologyDuality.dualLinearEquiv` packages the pairing as a `k`-linear equivalence.

In Situation [Tag 0B5D](https://stacks.math.columbia.edu/tag/0B5D), with `ω_X = H^{−1}(f^×(𝒪_{Spec k}))`, taking `F = 𝒪_X` gives `cohomologyOverFieldZeroDualizingSheafLinearEquiv`, `H⁰(X, ω_X) ≃ Hom_k(H¹(X, 𝒪_X), k)`, so `finrank_cohomologyOverField_zero_dualizingSheaf_eq_finrank_unit_one` makes their dimensions agree. The theorem `finsum_alternating_finrank_unit_eq_neg_dualizingSheaf` gives `χ(𝒪_X) = −χ(ω_X)`, with both sides written as alternating sums of cohomology dimensions, so that coherence of `ω_X` is not needed. Degrees above one vanish, and `dim_k H⁰(X, 𝒪_X)` and `dim_k H¹(X, ω_X)` both equal one. The isomorphism `H¹(X, ω_X) ≃ Hom_k(H⁰(X, 𝒪_X), k)` announced in the module docstring is not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Curves/VanishingResults/DualizingEulerCharacteristic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 6 declarations of the source file 5 are kept. The 1 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.CohenMacaulayCurveSituation.cohomologyOverFieldOneDualizingSheafLinearEquiv`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
