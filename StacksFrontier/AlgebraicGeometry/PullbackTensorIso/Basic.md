# Germs of the pullback–tensor comparison

Module `StacksFrontier.AlgebraicGeometry.PullbackTensorIso.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a morphism f : X ⟶ Y of ringed spaces and module sheaves A and B on Y, the file computes the canonical map `f^*(A ⊗ B) ⟶ f^*A ⊗ f^*B` on germs. It also gives the element formula for the stalk of a pullback and a stalkwise criterion for sheaf isomorphisms.

- `comparison_val_app_pullbackUnit` evaluates the comparison on pulled-back sections using its adjoint transpose. `germ_comparison_pullbackUnit` sends the germ of the pullback of a sheafified pure tensor to the germ of the sheafified tensor of the two pullbacks. `tensorStalkIso_germ_comparison` expresses the result as the pure tensor of the two pulled-back germs under the stalk–tensor identification.
- `pullbackStalkIso_inv_app_unit`, and its ringed-space version `ringedSpacePullbackStalkIso_inv_app_unit`, describe the inverse of the identification of the pullback stalk with L applied to the original stalk. The inverse sends the adjunction-unit image of a germ to the germ of the pulled-back section.
- For sheaves of modules over a sheaf of rings on a topological space, `isIso_of_bijective_stalk_map` gives the isomorphism criterion: a morphism whose maps on the underlying additive stalks are bijective at every point is an isomorphism.

The comparison formula follows from its defining formula on pure tensors and the germ formula for the stalk of a tensor product. The pullback-stalk formula follows by evaluating the unit identity for conjugate adjunction transformations. The isomorphism criterion is reduced to the stalkwise criterion `ExtensionByZeroModules.isIso_of_stalk_isIso`.

The pullback-stalk calculation takes `adjL`, an adjunction of L with restriction of scalars along the stalk ring map. The comparison formulas provide the germ calculation for Tag 01CD. The ringed spaces and module sheaves use a common universe. The module docstring also announces a criterion through isomorphisms of stalk modules and two identifications of spellings, which are not in the file.

Other Stacks Project references are Tag 01CB and Tag 00AB.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/PullbackTensorIso/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 11 declarations of the source file 8 are kept. The 3 left out are not needed by the results for which the extract is made: `Stacks.PullbackTensorIso.isIso_of_isIso_stalkFunctor_map`, `Stacks.PullbackTensorIso.structureSheafRing_eq_structureRingSheaf`, `Stacks.PullbackTensorIso.toTensorSheafSection_eq_tensorSheafUnit`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
