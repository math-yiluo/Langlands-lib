# Testing nonvanishing in a given basis

Module `StacksFrontier.AlgebraicGeometry.NormAmple.Nonvanishing`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `X` be a ringed space and `L` a sheaf of `𝒪_X`-modules. If `t` is a generator section of `L` on `U` in the sense of `GeneratorSections`, `exists_smul_grpGerm_eq_of_generator` expresses every germ at `x ∈ U` as a multiple of `t_x`: represent the germ on a neighbourhood and restrict to its intersection with `U`. When the stalks of `𝒪_X` are local rings and `L` is invertible, `notMem_maximalIdeal_smul_top_of_generator` proves that `t_x ∉ 𝔪_x L_x`, since the stalk is free of rank one and a generator of it has unit coordinate. Consequently, under the same hypotheses, if `s|_U = a • t` for a global section `s`, `mem_nonvanishingLocus_iff_isUnit_ringGerm` characterizes nonvanishing of `s` at `x ∈ U` by `a_x` being a unit of `𝒪_{X,x}`. The comparison with the vanishing locus of a map, announced in the module docstring, is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/NormAmple/Nonvanishing.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 7 declarations of the source file 3 are kept. The 4 left out are not needed by the results for which the extract is made: `Stacks.SheafOfModules.generatorSectionsOfNonvanishing`, `Stacks.SheafOfModules.nonvanishingLocus_sectionsMap_eq_setOf_not_zeroAt`, `Stacks.SheafOfModules.nonvanishingLocus_sectionsOfTop_generator`, `Stacks.SheafOfModules.sectionsMap_unitHomEquiv_symm_unitSections`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
