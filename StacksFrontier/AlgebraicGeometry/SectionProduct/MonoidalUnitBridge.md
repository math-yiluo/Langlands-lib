# Multiplication by a nonvanishing section on stalks

Module `StacksFrontier.AlgebraicGeometry.SectionProduct.MonoidalUnitBridge`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`ofUnitHom` turns a morphism `SheafOfModules.unit X.ringCatSheaf ⟶ L` out of Mathlib's free rank-one module into a morphism `𝟙_ X.Modules ⟶ L` out of the monoidal unit, by precomposing with the comparison isomorphism `AlgebraicGeometry.SheafOfModules.unitIso`. `app_bijective_ofUnitHom` shows that this preserves bijectivity on sections over an open, since the comparison is an isomorphism and hence bijective on sections (`app_bijective_of_hom_inv`, `app_bijective_of_eq_comp`).

For a global section `s` of `L`, `bijective_mapFun_mulRight_unitHomEquiv_symm` assumes a sheaf-tensor isomorphism `ψ : L ⊗ N ≅ 𝒪_X` and a neighborhood `W` of `x` contained in `X_s`. Then multiplication by `s`, the map `mulRight F (ofUnitHom (L.unitHomEquiv.symm s)) : F ⟶ F ⊗ L`, is bijective on the stalk at `x`, for arbitrary `F`. The proof obtains bijectivity on sections of the free rank-one map over all subopens of `W`, transfers it to the monoidal-unit map, and applies the stalkwise tensor result.

The module docstring also announces the inverse direction of `ofUnitHom` and the resulting bijections on morphisms and with global sections, the identification of the monoidal unit with the sheafification of the free rank-one sheaf, a transport formula for multiplication, and the stalk result for an arbitrary morphism out of the monoidal unit; none of these is in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/SectionProduct/MonoidalUnitBridge.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 20 declarations of the source file 5 are kept. The 15 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
