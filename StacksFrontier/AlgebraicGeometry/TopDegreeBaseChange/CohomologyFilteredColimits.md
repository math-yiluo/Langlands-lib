# Filtered colimits and vanishing for quasi-coherent modules

Module `StacksFrontier.AlgebraicGeometry.TopDegreeBaseChange.CohomologyFilteredColimits`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a sheaf of rings `R` on a space `X`, the module-valued derived functors of evaluation on a quasi-compact open preserve filtered colimits under the quasi-compact basis (`PrespectralSpace X`) and quasi-separatedness hypotheses (Tag 01FF). `preservesColimitsOfShape_rightDerived_evaluation_of_isCompact` states this for the `ℕ`-indexed `rightDerived`, by reflecting the abelian-group-valued statement along the forgetful functor, and `preservesColimitsOfShape_rightDerivedPlus_evaluation_of_isCompact` for the `ℤ`-indexed `rightDerivedPlus`. `preservesColimitsOfShape_rightDerivedPlus_moduleGlobalSections_of_isFiltered` applies the latter to derived global sections on a quasi-compact quasi-separated scheme.

`isZero_colimit_of_isZero`: a colimit of zero objects is zero. Hence `isZero_rightDerivedPlus_moduleGlobalSections_colimit_of_forall_isZero`: if cohomology in a fixed degree vanishes on every member of a filtered system, it vanishes on its colimit. In particular, `isZero_rightDerivedPlus_moduleGlobalSections_of_forall_isFinitePresentation`: vanishing for every finitely presented module implies vanishing for every quasi-coherent module on a quasi-compact quasi-separated scheme, since such a module is a directed colimit of finitely presented ones (Tag 01PK). The module docstring also lists the form of Tag 01FF as invertibility of the canonical map `colimᵢ Hᑫ(U, Fᵢ) ⟶ Hᑫ(U, colimᵢ Fᵢ)`, the one it says carries the tag attribute; that form is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/TopDegreeBaseChange/CohomologyFilteredColimits.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 9 declarations of the source file 6 are kept. The 3 left out are not needed by the results for which the extract is made: `Stacks.AlgebraicGeometry.TopDegreeBaseChange.isIso_colimit_post_rightDerived_moduleGlobalSections`, `Stacks.AlgebraicGeometry.TopDegreeBaseChange.preservesColimitsOfShape_rightDerived_moduleGlobalSections_of_isFiltered`, `Stacks.Cohomology.ModuleColimit.isIso_colimit_post_rightDerived_evaluation_of_isCompact`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
