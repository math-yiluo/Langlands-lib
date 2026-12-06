# Linear duality for first cohomology in dimension at most one

Module `StacksFrontier.AlgebraicGeometry.Curves.VanishingResults.DualizingDimensionDuality`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a proper scheme `X` over a field `k` of dimension at most one and a quasi-coherent sheaf `F`, `clauseFiveLinearEquiv` identifies `Hom(F, ω_X)` with the `k`-linear dual of `H¹(X, F)` as vector spaces, upgrading the additive isomorphism of clause (5) of [Tag 0BS2](https://stacks.math.columbia.edu/tag/0BS2). The `k`-linear structures on sheaf maps and on global sections are taken as instance arguments. `cohomologyOverFieldMap_smul_id` shows `Hⁿ(X, a • 𝟙) = a • 𝟙`, and `clauseFiveAddEquiv_smul` combines it with naturality of the additive equivalence at `a • 𝟙` to prove that the equivalence commutes with scalars.

If `F` is also coherent, finite dimensionality of `H¹(X, F)` on a proper scheme makes the dual have the same dimension, and `finrank_hom_dualizingSheafOverField_eq_finrank_cohomologyOverField_one` gives `dim_k Hom(F, ω_X) = dim_k H¹(X, F)`, again with the linear structures as instance arguments.

The separate `cohomologyOverFieldZeroLinearEquivGlobalSectionsOver` identifies `H⁰(X, M)` with global sections over the base as `k`-vector spaces, reconciling two spellings of the global-sections functor.

Only this single degree of the duality is treated; the higher Ext comparisons are not deduced. The module docstring also announces `Hom(𝒪_X, M) ≃ Γ(X, M)` and its consequence `dim_k H⁰(X, ω_X) = dim_k H¹(X, 𝒪_X)`; neither is in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Curves/VanishingResults/DualizingDimensionDuality.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 9 declarations of the source file 5 are kept. The 4 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.finrank_cohomologyOverField_zero_dualizingSheafOverField_eq_finrank_one_unit`, `AlgebraicGeometry.finrank_cohomologyOverField_zero_eq_finrank_hom_unit`, `AlgebraicGeometry.unitHomEquivSectionsTop`, `AlgebraicGeometry.unitHomLinearEquivGlobalSections`.
- 1 command that is not a declaration is left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
