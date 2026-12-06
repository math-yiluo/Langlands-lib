# An exact functor across a change of derived source model

Module `StacksFrontier.Homology.DerivedCategory.ModelComparisonExactFunctor`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`StacksDraft.DerivedModel.modelEquivCompMapDerivedCategoryIso`: let `F : C ⥤ D` be an additive functor of abelian categories preserving finite limits and finite colimits, let `h₁`, `h₂` be two chosen derived-category models of C and `hD` one of D. Passing from the first model of `D(C)` to the second by `modelEquiv h₁ h₂` and then applying `F.mapDerivedCategory` is naturally isomorphic to applying `F.mapDerivedCategory` from the first model.

Both composites are liftings along the first localization functor `Q` of the same functor `F.mapHomologicalComplex ⋙ Q` on complexes, one through `modelCompQIso` and `mapDerivedCategoryFactors` for the second model, the other through `mapDerivedCategoryFactors` for the first; `Localization.liftNatIso` applied to the identity gives the isomorphism.

The module docstring also announces the comparison for a change of the model of the target, which the file does not contain.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Homology/DerivedCategory/ModelComparisonExactFunctor.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 2 declarations of the source file 1 are kept. The 1 left out are not needed by the results for which the extract is made: `StacksDraft.DerivedModel.mapDerivedCategoryCompModelEquivIso`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
