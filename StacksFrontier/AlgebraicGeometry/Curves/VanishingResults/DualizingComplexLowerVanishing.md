# Lower vanishing for a dualizing complex over a field

Module `StacksFrontier.AlgebraicGeometry.Curves.VanishingResults.DualizingComplexLowerVanishing`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

On a proper scheme `X` over a field `k` of dimension at most `d`, `isZero_homology_dualizingComplexOverField_of_dim_le` gives `Hʲ(ω_X^•) = 0` for every `j ≤ −d−1`, where `ω_X^• = f^×(𝒪_{Spec k})` is the dualizing complex over the field.

`isQuasicoherent_homology_truncLE_obj` shows that the truncation `τ^{≤a}` preserves quasi-coherence of cohomology sheaves, and `truncLEQuasiCoherent` is the resulting truncation on objects with quasi-coherent cohomology. For `a ≤ −d−1`, `isZero_derivedCohomologyOverField_truncLE` uses the amplitude bound for derived global sections to get `H⁰(X, τ^{≤a}K) = 0` for such `K`. Duality then makes the canonical map `τ^{≤a}(ω_X^•) → ω_X^•` zero, in `truncLEι_dualizingComplexOverField_eq_zero_of_dim_le`. In degrees at most `a` this map induces isomorphisms on cohomology, and `isZero_of_isIso_of_eq_zero` (an isomorphism equal to zero has zero target) forces those cohomology sheaves to vanish.

For dimension at most one, `isZero_homology_dualizingComplexOverField_of_le_neg_two` gives `Hʲ(ω_X^•) = 0` for `j ≤ −2`, and `isGE_dualizingComplexOverField` records `ω_X^•` in `D^{≥−1}`. This is only a lower cohomological bound. The module docstring also announces the `D^{≥−d}` form for dimension at most `d`, the case `a = −2` of the vanishing map, and copies of the results for Cohen–Macaulay curves; these are not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Curves/VanishingResults/DualizingComplexLowerVanishing.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 13 declarations of the source file 8 are kept. The 5 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.CohenMacaulayCurveSituation.isGE_dualizingComplexOverField`, `AlgebraicGeometry.CohenMacaulayCurveSituation.isZero_homology_dualizingComplexOverField_of_le_neg_two`, `Stacks.Duality.isGE_dualizingComplexOverField_of_dim_le`, `Stacks.Duality.isZero_derivedCohomologyOverField_truncLE_neg_two`, `Stacks.Duality.truncLEι_dualizingComplexOverField_eq_zero`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
