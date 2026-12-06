# Small derived-category models and coproducts

Module `StacksFrontier.Homology.DerivedCategory.LocallySmall`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let C be an abelian category that is Grothendieck abelian in a universe w, with any choice of derived category `HasDerivedCategory.{w'} C`. `Stacks.SmallDerivedCategory.derivedCategoryQ_preservesCoproducts` says that the localization `Q` from cochain complexes to `D(C)` preserves coproducts indexed by any `J : Type w`. Representing each member of a family by a complex and applying `Q` to the termwise coproduct gives `hasColimitsOfShape_discrete_derivedCategory` and `hasCoproducts_derivedCategory`: `D(C)` has w-indexed coproducts.

The file defines, as `abbrev`s and not global instances, derived-category models with morphisms in `Type u` from Tag 079Q: `ModuleCat.hasDerivedCategory` for modules over a ring, `SheafOfModules.hasDerivedCategory` for sheaves of modules over a sheaf of rings on a small site, and `AlgebraicGeometry.Scheme.Modules.hasDerivedCategory` for `𝒪_X`-modules. `open scoped Stacks.SmallDerivedModel` makes all three instances. At the last model, the instance `AlgebraicGeometry.Scheme.Modules.hasColimitsOfShape_discrete_derivedCategory` gives coproducts indexed by `Type u`.

The module docstring also announces the Brown representability consequence for `D(𝒪_X)`, an exact right adjoint, which the file does not contain.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Homology/DerivedCategory/LocallySmall.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 9 declarations of the source file 7 are kept. The 2 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.Scheme.Modules.exists_isTriangulated_rightAdjoint_of_compactlyGenerated`, `SheafOfModules.hasColimitsOfShape_discrete_derivedCategory`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
