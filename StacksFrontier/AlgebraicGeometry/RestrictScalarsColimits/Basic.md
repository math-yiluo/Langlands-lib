# Restriction of scalars for sheaves preserves colimits

Module `StacksFrontier.AlgebraicGeometry.RestrictScalarsColimits.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a morphism of sheaves of rings `α : R ⟶ R′` on a site, restriction of scalars `SheafOfModules.restrictScalars α` preserves colimits of shape `K` (`preservesColimitsOfShape_restrictScalars`), under the standing sheafification hypotheses on abelian groups and assuming abelian groups have colimits of shape `K`; `preservesColimitsOfSize_restrictScalars` is the corresponding instance for colimits of a given size. Forgetting the module structure preserves those colimits (`preservesColimitsOfShape_toSheaf`), by comparing module sheafification with abelian sheafification and using that the counit of the sheafification adjunction is invertible (`preservesColimitsOfShape_of_isIso_counit`, a general lemma on adjunctions with invertible counit). The forgetful functor also reflects these colimits, and restriction of scalars leaves the underlying abelian sheaf unchanged (`restrictScalars_comp_toSheaf`). The module docstring also announces preservation of finite colimits and finite limits; these are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/RestrictScalarsColimits/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 7 declarations of the source file 5 are kept. The 2 left out are not needed by the results for which the extract is made: `Stacks.AlgebraicGeometry.RestrictScalarsColimits.preservesFiniteColimits_restrictScalars`, `Stacks.AlgebraicGeometry.RestrictScalarsColimits.preservesFiniteLimits_restrictScalars`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
