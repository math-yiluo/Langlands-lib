# Stalks of inverse-image ideal sheaves

Module `StacksFrontier.AlgebraicGeometry.ResolutionsAndBounds.IdealSheafStalk`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a morphism of schemes `f : X ⟶ Y`, an ideal sheaf `I` on `Y` and a point `x` of `X`, `stalk_comap` identifies the stalk at `x` of the inverse image ideal sheaf `I.comap f` with the image of the stalk of `I` at `f(x)` under the map of local rings `f.stalkMap x : 𝒪_{Y,f(x)} → 𝒪_{X,x}`. The proof chooses an affine open neighbourhood `V` of `f(x)`, then an affine open neighbourhood `U` of `x` inside `f⁻¹(V)`, computes both stalks as images under germ maps of the ideals at `U` and at `V` (`stalk_eq_map_germ`), and uses the formula for the inverse image ideal on affine opens. The compatibility of `f.appLE` with germs and the stalk map makes the two composite extensions agree. No flatness or finiteness of `f` is required.

The module docstring also announces the stalks of products, of powers and of the product ideal sheaf on a fibre product; these are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ResolutionsAndBounds/IdealSheafStalk.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 6 declarations of the source file 2 are kept. The 4 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.IdealSheafData.stalk_externalProduct`, `AlgebraicGeometry.IdealSheafData.stalk_externalProduct_pow`, `AlgebraicGeometry.IdealSheafData.stalk_mul`, `AlgebraicGeometry.IdealSheafData.stalk_pow`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
