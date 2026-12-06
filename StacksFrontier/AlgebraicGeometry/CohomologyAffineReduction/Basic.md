# Acyclicity of pushforward of an injective module sheaf

Module `StacksFrontier.AlgebraicGeometry.CohomologyAffineReduction.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a morphism `f : X ⟶ Y` of schemes, `ringedSpace` and `hom` give the underlying ringed spaces and their morphism. The instances `pushforward_additive` and `pushforward_preservesFiniteLimits` give additivity and left exactness of `Scheme.Modules.pushforward f`, by identifying it with the pushforward `modulePushforward (hom f)` for the underlying ringed-space morphism. The local instances `sheafOfModules_abelian` and `sheafOfModules_enoughInjectives` state that module sheaves on a scheme form an abelian category with enough injectives, in the spelling `SheafOfModules X.ringCatSheaf`.

For any open `V` of `Y` and injective `I : X.Modules`, `rightAcyclic_schemePushforward_obj` proves that `f_* I` is right acyclic, in the library's sense `stacksRightAcyclic`, for the module-valued sections functor `Γ(V, -)`. It applies the ringed-space theorem `rightAcyclic_modulePushforward_obj` (the acyclicity input of Tag 01EX) to the underlying morphism. This is acyclicity for sections, weaker than preservation of injectives by `f_*`; the result imposes neither affineness nor properness on `f`.

The module docstring also announces lemmas identifying the ring sheaf and the pushforward of the underlying ringed space with those of the scheme, global sections on `X` with pushforward followed by global sections on `Y`, the cohomology on `X` with the right derived functor of that composite, and sections valued in abelian groups with module-valued sections followed by forgetting; none of them is in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/CohomologyAffineReduction/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 14 declarations of the source file 7 are kept. The 7 left out are not needed by the results for which the extract is made: `Stacks.SchemeCohomology.Hfunctor_eq_rightDerived_comp`, `Stacks.SchemeCohomology.modulePushforward_hom`, `Stacks.SchemeCohomology.opensMap_obj_top`, `Stacks.SchemeCohomology.pushforward_comp_secF`, `Stacks.SchemeCohomology.pushforward_comp_secF_additive`, `Stacks.SchemeCohomology.ringSheaf_ringedSpace`, `Stacks.SchemeCohomology.secF_eq_evaluation_comp_forget`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
