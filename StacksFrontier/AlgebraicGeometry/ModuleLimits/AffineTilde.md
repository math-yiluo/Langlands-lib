# Pullback along a scheme isomorphism is an equivalence

Module `StacksFrontier.AlgebraicGeometry.ModuleLimits.AffineTilde`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For an isomorphism of schemes e : X ≅ Y, `AlgebraicGeometry.Scheme.Modules.pullbackEquivOfIso e` is an equivalence between the categories of sheaves of modules on Y and on X, with pullback along `e.hom` as functor and pullback along `e.inv` as quasi-inverse. Its unit and counit isomorphisms are composites of the comparisons `pullbackId`, `pullbackCongr` and `pullbackComp`, and `CategoryTheory.Equivalence.mk` adjusts the unit so that no triangle identity is checked by hand. The instance `isEquivalence_pullback_of_isIso` deduces that pullback along any morphism f with `IsIso f` is an equivalence.

The functor M ↦ M~ on an affine scheme, its full faithfulness, the description of modules of finite presentation on an affine scheme as M~ for a finitely presented module of global sections, and its compatibility with pullback along a morphism of affine schemes, which the module docstring describes, are not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ModuleLimits/AffineTilde.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 9 declarations of the source file 2 are kept. The 7 left out are not needed by the results for which the extract is made: `Stacks.AlgebraicGeometry.AffineTilde.exists_iso_tildeOf`, `Stacks.AlgebraicGeometry.AffineTilde.instFaithfulModuleCatCarrierObjOppositeOpensCarrierCarrierCommRingCatPresheafOpOpensTopModulesTildeOf`, `Stacks.AlgebraicGeometry.AffineTilde.instFullModuleCatCarrierObjOppositeOpensCarrierCarrierCommRingCatPresheafOpOpensTopModulesTildeOf`, `Stacks.AlgebraicGeometry.AffineTilde.tildeOf`, `Stacks.AlgebraicGeometry.AffineTilde.tildeOfPullbackIso`, `Stacks.AlgebraicGeometry.AffineTilde.tildeOfPullbackIsoApp`, `Stacks.AlgebraicGeometry.AffineTilde.tildeOfPullbackIsoApp_naturality`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
