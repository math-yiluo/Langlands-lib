# Reducedness of a smooth scheme over a field

Module `StacksFrontier.AlgebraicGeometry.Variety.Bertini.VanishingDivisorOneStepReduction`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

If `X → Spec k` is smooth over a field, X is reduced (`Stacks.SectionsVanishingOnSubscheme.isReduced_of_smooth_over_field`). Smoothness gives flatness and geometric reducedness. Reducedness of the total space then follows from the reduced, locally Noetherian base. Neither perfectness of the field nor irreducibility or properness of X is assumed. No divisor is constructed: the module docstring announces the one-step dimension reduction of the Bertini step of Tag 0FH7, together with integrality and local-dimension lemmas for smooth schemes, and these results are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Variety/Bertini/VanishingDivisorOneStepReduction.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 4 declarations of the source file 1 are kept. The 3 left out are not needed by the results for which the extract is made: `Stacks.SectionsVanishingOnSubscheme.exists_bound_forall_exists_smooth_geometricallyIrreducible_divisorOnX_pair`, `Stacks.SectionsVanishingOnSubscheme.isIntegral_of_smooth_of_geometricallyIrreducible`, `Stacks.SectionsVanishingOnSubscheme.topologicalKrullDimAt_eq_of_smooth_of_irreducibleSpace`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
