# Elements of a product of abelian groups

Module `StacksFrontier.Topology.Sheaves.Cohomology.CechGaps.ShortExact`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a family (A_j)_{j∈J} of abelian groups, with J and the groups in one universe u, the file gives two element-level facts about the categorical product ∏ᶜ A in `AddCommGrpCat`. `pi_ext`: an element of the product is determined by its components. `piMap_π_apply`: for maps p_j : A_j → B_j, the j-th component of `Limits.Pi.map p` applied to a is p_j applied to the j-th component of a.

The module docstring announces the short exactness of the Čech complexes of a short exact sequence and related results on products and sections; the file holds none of them, only these two lemmas.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/Cohomology/CechGaps/ShortExact.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 8 declarations of the source file 2 are kept. The 6 left out are not needed by the results for which the extract is made: `Stacks.CechGaps.exists_piMap_eq`, `Stacks.CechGaps.piShortComplex`, `Stacks.CechGaps.piShortComplex_zero`, `Stacks.CechGaps.shortExact_map_cechComplexFunctor`, `Stacks.CechGaps.shortExact_map_secF`, `Stacks.CechGaps.shortExact_piShortComplex`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- The one reference to EGA or SGA that the source writes as an attribute of that library belongs to a declaration left out.
