# Cohomology and direct sums on quasi-compact opens

Module `StacksFrontier.AlgebraicGeometry.TopDegreeBaseChange.CohomologyDirectSums`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `R` be a sheaf of rings on a topological space `X`, with sheafification of abelian-group presheaves, the maps inverted by sheafification the locally bijective ones, and enough injectives in the category of sheaves of `R`-modules. `additive_Hfunctor` shows that the functors H^q(U,−) are additive, read off the `δ`-functor `Stacks.Cohomology.ModuleDelta.cohomologyDeltaFunctor`.

On a space whose quasi-compact opens form a basis (`PrespectralSpace X`) and which is quasi-separated, `preservesColimitsOfShape_Hfunctor_of_isFiltered` shows that cohomology over a quasi-compact U preserves filtered colimits (Tag 01FF). Additivity gives preservation of finite direct sums, and an arbitrary direct sum is a filtered colimit of its finite partial sums. Thus `preservesColimitsOfShape_discrete_Hfunctor`: every H^q(U,−) also preserves direct sums indexed by any `J : Type u`. The module docstring also lists a cofan form of this result, which is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/TopDegreeBaseChange/CohomologyDirectSums.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 4 declarations of the source file 3 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.Cohomology.DirectSum.isColimitMapCofan_Hfunctor`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
