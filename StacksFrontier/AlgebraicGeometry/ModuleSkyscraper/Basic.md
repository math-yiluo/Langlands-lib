# Module skyscrapers and the stalk adjunction

Module `StacksFrontier.AlgebraicGeometry.ModuleSkyscraper.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a sheaf of rings O on a space X and a point x, the module skyscraper construction turns an Oₓ-module M into a sheaf of O-modules. The construction applies to sheaves of rings in `RingCat`, with the space, rings, and modules in the same universe.

`Stacks.ModuleSkyscraper.presheafObj` uses functions from the lifted proposition `PLift (x ∈ U)` into M as sections over U. Thus the section module is M over a neighborhood of x and zero over any other open. On neighborhoods O(U) acts through the germ map to Oₓ. The restrictions give `sheafObj`, and applying a linear map pointwise gives the action on morphisms of `Stacks.ModuleSkyscraper.functor`. For gluing, every member of a cover that contains x supplies the same value, by compatibility on intersections.

`stalkIso` identifies M with the stalk at x of its skyscraper via the germ of the constant global section. A germ over any neighborhood is represented by such a section, and equality of two constant germs can be checked on one smaller neighborhood.

For any sheaf of O-modules P, `ofStalkHom` sends an Oₓ-linear map from Pₓ to M to a morphism from P to the skyscraper by applying the map to germs. `homEquiv` inverts this construction by taking the stalk and using `stalkIso`. Naturality of this bijection supplies `adjunction`, with the module-valued stalk as left adjoint and the skyscraper as right adjoint. The `IsLeftAdjoint` and `IsRightAdjoint` instances that the module docstring mentions with it are not in the file.

References include Tag 009A and Tag 009C.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ModuleSkyscraper/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 31 declarations of the source file 29 are kept. The 2 left out are not needed by the results for which the extract is made: `Stacks.ModuleSkyscraper.instIsLeftAdjointSheafOfModulesOpensCarrierModuleCatCarrierStalkRingCatObjFunctorOppositeIsSheafGrothendieckTopologyStalkFunctor`, `Stacks.ModuleSkyscraper.instIsRightAdjointSheafOfModulesOpensCarrierModuleCatCarrierStalkFunctor`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
