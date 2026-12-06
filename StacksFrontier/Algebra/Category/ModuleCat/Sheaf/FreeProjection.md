# Coordinate projections of a free sheaf of modules

Module `StacksFrontier.Algebra.Category.ModuleCat.Sheaf.FreeProjection`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a sheaf of rings `R` on a site with weak abelian-group sheafification whose weak equivalences are the locally bijective maps, `SheafOfModules.freeProjection i` is the map from the free sheaf indexed by `I` to the unit sheaf obtained from the coproduct property. Its composite with the inclusion of summand `i` is the identity (`SheafOfModules.ιFree_comp_freeProjection_self`), and with any other inclusion is zero (`SheafOfModules.ιFree_comp_freeProjection_of_ne`). No decidable equality on `I` is required.

For a finite index type, `SheafOfModules.sum_freeProjection_comp_ιFree` sums projection–inclusion composites to the identity: after precomposing with each inclusion, only its own term survives. Composing that identity with a map into the free sheaf gives the coordinate sum in `SheafOfModules.eq_sum_comp_freeProjection_comp_ιFree`.

The index type and the modules live in the universe of the ring. The module docstring also lists the two equations combined into one `if` for a decidable index type; that form is not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Category/ModuleCat/Sheaf/FreeProjection.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 10 declarations of the source file 8 are kept. The 2 left out are not needed by the results for which the extract is made: `SheafOfModules.ιFree_comp_freeProjection`, `SheafOfModules.ιFree_comp_freeProjection_assoc`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
