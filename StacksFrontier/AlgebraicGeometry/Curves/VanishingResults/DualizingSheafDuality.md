# The dualizing sheaf and vanishing of first extensions

Module `StacksFrontier.AlgebraicGeometry.Curves.VanishingResults.DualizingSheafDuality`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a proper scheme over a field, `dualizingModuleOverField f m` is the cohomology sheaf in degree `−m` of the dualizing complex, and `dualizingSheafOverField` takes `m = 1`. If the complex has no cohomology below degree `n`, `truncLEIsoSingleHomology` identifies its truncation `τ^{≤n}` with its `n`th cohomology sheaf placed in degree `n`; `singleShiftIsoTruncLEHomology` reads this with the shift on the left, and in dimension at most one `singleShiftOneIsoTruncLE` identifies `ω_X[0]⟦1⟧` with `τ^{≤−1}` of the dualizing complex. The unshifted form `τ^{≤−1}(ω_X^•) ≅ ω_X[1]` announced in the module docstring is not in this file.

`eq_zero_of_comp_truncLEι_app_eq_zero` is a general triangulated statement: a map into `τ^{≤n}X` from an object of `D^{≤n+1}` that the canonical map to `X` kills is zero. The theorem `subsingleton_zExt_one_dualizingSheafOverField` gives `Ext¹(F, ω_X) = 0` for quasi-coherent `F` with `H⁰(X, F) = 0` in dimension at most one: derived duality kills maps from `F` in degree zero into the dualizing complex (`eq_zero_of_isZero_derivedCohomology`), and the truncation statement makes maps into the shifted dualizing sheaf vanish too. `isZero_cohomologyOverField_zero_of_subsingleton` and `subsingleton_zExt_one_dualizingSheafOverField_of_subsingleton` restate the hypothesis as triviality of the global sections. A separate comparison, `subsingleton_cohomologyOverField_of_subsingleton_zExt`, turns vanishing of `Extⁿ(𝒪_X, F)` into vanishing of `Hⁿ(X, F)`.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Curves/VanishingResults/DualizingSheafDuality.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 14 declarations of the source file 11 are kept. The 3 left out are not needed by the results for which the extract is made: `Stacks.Duality.dualizingModuleOverField_dim_eq_relativeDualizingModule`, `Stacks.Duality.dualizingSheafOverField_eq_relativeDualizingModule`, `Stacks.Duality.truncLEIsoSingleDualizingSheaf`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
