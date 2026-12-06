# First cohomology of the dualizing sheaf is a line

Module `StacksFrontier.AlgebraicGeometry.Curves.VanishingResults.DualizingFirstCohomologyDimension`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

In the Cohen–Macaulay curve situation, `finrank_cohomologyOverField_one_dualizingSheafOverField_eq_one` shows that the canonical dualizing sheaf `ω_X` has one-dimensional first cohomology over the base field `k`.

For the upper bound, `finrank_hom_unit_dualizingComplex_eq_one` uses derived duality to identify the derived Hom from `𝒪_X[0]` to the dualizing complex with the dual of `H⁰(X, 𝒪_X) = k`, a line. `exists_injective_firstCohomology_to_hom_dualizingComplex` embeds `H¹(X, ω_X)` linearly into that Hom, through the identification of `ω_X[0]⟦1⟧` with the truncation `τ^{≤−1}` of the dualizing complex. Hence `finrank_cohomologyOverField_one_dualizingSheaf_le_one` and `finiteDimensional_cohomologyOverField_one_dualizingSheaf`.

For the lower bound, `subsingleton_of_subsingleton_dual` says that a vector space with trivial dual is trivial, and `not_isAffine` that `X` is not affine, since its global functions form a field while its dimension is one. `not_subsingleton_cohomologyOverField_one_dualizingSheaf` then shows `H¹(X, ω_X) ≠ 0`: otherwise first-cohomology duality would make `End(ω_X)` trivial, so `ω_X = 0`, forcing `H¹` of every quasi-coherent sheaf to vanish, and Serre’s affineness criterion would make `X` affine.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Curves/VanishingResults/DualizingFirstCohomologyDimension.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 9 declarations of the source file 8 are kept. The 1 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.CohenMacaulayCurveSituation.isLE_derivedStructureSheaf_obj`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
