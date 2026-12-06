# Support read on the additive stalk functor

Module `StacksFrontier.AlgebraicGeometry.Morphisms.Support.Functoriality`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a sheaf of modules over a sheaf of rings on a topological space, membership in the support is equivalent to nontriviality of its image under the underlying additive stalk functor (`SheafOfModules.mem_supp_iff_nontrivial_stalkAddCommGroupFunctor_obj`). A zero sheaf has empty support, since the stalk functor sends it to a zero group (`SheafOfModules.supp_eq_empty_of_isZero`). The module docstring also announces results on exact complexes and retracts; the file does not hold them.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Morphisms/Support/Functoriality.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 4 declarations of the source file 2 are kept. The 2 left out are not needed by the results for which the extract is made: `SheafOfModules.supp_subset_of_retract`, `SheafOfModules.supp_subset_union_of_exact`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
