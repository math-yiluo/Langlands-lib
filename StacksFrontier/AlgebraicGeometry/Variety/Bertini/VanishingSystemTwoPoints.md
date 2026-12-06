# Finiteness of a closed subscheme supported on two closed points

Module `StacksFrontier.AlgebraicGeometry.Variety.Bertini.VanishingSystemTwoPoints`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `X → Spec k` be proper over a field, and let I be ideal-sheaf data on X with support `{x, x′}` for closed points `x, x′`. `isFinite_subschemeι_comp_of_coe_support_eq_pair` proves that the associated closed subscheme is finite over k. Its underlying space embeds in a finite discrete subspace, so its topological Krull dimension is at most zero. Its structural morphism is proper, and the zero-dimensional properness criterion gives finiteness. Neither reducedness of the closed subscheme nor `x ≠ x′` is required. The module docstring also announces the Bertini step for such an ideal sheaf and for the vanishing ideal sheaf of the two points; these results are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Variety/Bertini/VanishingSystemTwoPoints.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 3 declarations of the source file 1 are kept. The 2 left out are not needed by the results for which the extract is made: `Stacks.SectionsVanishingOnSubscheme.exists_bound_forall_exists_ne_zero_smooth_divisorOnX_pair`, `Stacks.SectionsVanishingOnSubscheme.exists_bound_forall_exists_ne_zero_smooth_divisorOnX_vanishingIdeal_pair`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
