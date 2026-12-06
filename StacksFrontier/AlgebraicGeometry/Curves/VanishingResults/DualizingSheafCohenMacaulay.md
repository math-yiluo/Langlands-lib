# No zero-dimensional coherent submodule of the dualizing sheaf

Module `StacksFrontier.AlgebraicGeometry.Curves.VanishingResults.DualizingSheafCohenMacaulay`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a proper scheme `X` over a field, of dimension at most one, `subsingleton_hom_dualizingSheafOverField_of_supp_dim_le_zero` gives only the zero map from a coherent module `M` with support of dimension at most zero to the dualizing sheaf `ω_X`. Such an `M` has `H¹(X, M) = 0` by cohomology vanishing for its support, and the first-cohomology duality identifies its maps to `ω_X` with the dual of that group. If a map is monic, `isZero_of_mono_dualizingSheafOverField_of_supp_dim_le_zero` then gives `M = 0` by cancellation. The nonvanishing of `ω_X` in the curve situation, announced in the module docstring, is not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Curves/VanishingResults/DualizingSheafCohenMacaulay.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 3 declarations of the source file 2 are kept. The 1 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.CohenMacaulayCurveSituation.not_isZero_dualizingSheafOverField`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
