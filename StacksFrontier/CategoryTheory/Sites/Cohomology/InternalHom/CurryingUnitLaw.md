# The left tensor unit law for internal-Hom currying

Module `StacksFrontier.CategoryTheory.Sites.Cohomology.InternalHom.CurryingUnitLaw`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

With the structure sheaf `O` in degree zero (`structureSheafComplex X`), `structureSheafHomIso_inv_comp_sheafHomTensorCurryIso'` proves `(structureSheafHomIso X (SheafHom(L, M))).inv ≫ (sheafHomTensorCurryIso X O[0] L M).hom = homMap X (structureSheafComplexTensorLeftIso X L).hom (𝟙 M)`: reading `SheafHom(L, M)` as `SheafHom(O[0], SheafHom(L, M))` and currying is precomposition with the left unit isomorphism `Tot(O[0] ⊗_O L) ≅ L`. The file assumes sheafification of abelian sheaves with `WEqualsLocallyBijective`, additivity of the sheaf tensor product in each variable, and existence of all total tensor complexes.

`applyHomSectionOver_structureSheafHomIso_inv_one` computes evaluation of the inserted Hom at the unit section over an arrow `g : W ⟶ U`: it returns the restricted section. `curryFun_structureSheafHomIso_inv` proves equality on local homogeneous tensors: use linearity to reduce the degree-zero unit term to `1 ⊗ l`, and use its vanishing in all other degrees. Extensionality gives the chain-map identity.

The module docstring also announces the same identity with the collapse written `λ_ L`; that form is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Cohomology/InternalHom/CurryingUnitLaw.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 5 declarations of the source file 4 are kept. The 1 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.RingedSite.structureSheafHomIso_inv_comp_sheafHomTensorCurryIso`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
