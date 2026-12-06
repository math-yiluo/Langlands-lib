# The composite of two bounded below right derived functors

Module `StacksFrontier.Topology.Sheaves.Cohomology.ModulePushforwardComparison.BoundedBelowComplexes`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let F : C ⥤ D and G : D ⥤ E be additive functors between abelian categories with derived categories, C and D having enough injectives. `isRightDerivedFunctor_comp_of_rightAcyclic_obj_injective` proves that if F sends every injective object to an object right acyclic for G (`stacksRightAcyclic`), then RG ∘ RF on D⁺, with the comparison transformation of Tag 05T2 built from the units of RF and RG, is a right derived functor of G ∘ F along the localization K⁺(C) ⥤ D⁺(C). By Tag 015M (`Functor.isIso_iff_rightAcyclic_obj_injective`) the canonical map from R(G ∘ F) to RG ∘ RF is invertible under this hypothesis, and `Functor.isRightDerivedFunctor_iff_isIso_rightDerivedDesc` turns this into the universal property.

The module docstring also announces the comparison of Tag 01F1 part (2) for bounded below complexes, between higher direct images of sheaves of modules and of the underlying abelian sheaves; it is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/Cohomology/ModulePushforwardComparison/BoundedBelowComplexes.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 7 declarations of the source file 1 are kept. The 6 left out are not needed by the results for which the extract is made: `Stacks.Cohomology.ModulePushforwardComparison.abelianPushforwardDerivedUnit`, `Stacks.Cohomology.ModulePushforwardComparison.isRightDerivedFunctor_abelianPushforwardDerivedUnit`, `Stacks.Cohomology.ModulePushforwardComparison.isRightDerivedFunctor_modulePushforwardDerivedUnit`, `Stacks.Cohomology.ModulePushforwardComparison.modulePushforwardDerivedUnit`, `Stacks.Cohomology.ModulePushforwardComparison.rightDerivedFunctorPlus_modulePushforward_forget_iso`, `Stacks.Cohomology.ModulePushforwardComparison.rightDerivedFunctorPlus_modulePushforward_forget_iso_unit`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
