# Coherence of tensor comparisons under scheme pullback

Module `StacksFrontier.AlgebraicGeometry.TensorSheafSpellingIso.Strict`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For sheaves of modules on a ringed space, `tensorSheafMap_eq_tensorHom` identifies the bifunctorial map on the sheafified tensor product with the tensor of morphisms in the monoidal structure `Stacks.PullbackGradedAlgebra.monoidalCategory`, since both are obtained by sheafifying the same map; `tensorSheafMap_id_right_eq_whiskerRight` is its case of a right whiskering. On a scheme, with the monoidal structure `Stacks.SheafInternalHom.schemeMonoidalCategory`, `tensorIsoTensorModules_naturality` makes the comparison `tensorIsoTensorModules` of the monoidal tensor product with the tensor product sheaf `tensorModules` natural in both variables. For `j : Y′ ⟶ Y`, `pullbackCotensorator_comp_tensorIso` states that the cotensorator `j^*(A ⊗ B) ⟶ j^*A ⊗ j^*B` followed by the comparison on `Y′` equals `j^*` of the comparison on `Y` followed by the comparison `pullbackTensorModules` of Stacks Tag 01CD. `unitPullbackHom_eq_pullbackUnitComparison` (by `rfl`) writes the unit morphism `unitPullbackHom j` as the structure-sheaf comparison `pullbackUnitComparison` conjugated by the comparisons `unitComparison` of the two unit objects.

For `f : W ⟶ W′` and `g : W′ ⟶ W″`, `pullbackCompIso` identifies `f^*g^*` with `(f ≫ g)^*`, and `pullbackCompIso_hom_app_tensorModules` makes it compatible with the comparison of Tag 01CD in the `tensorModules` spelling. The identity `pullbackCotensorator_comp` states that the cotensorator of `f ≫ g` agrees with the two cotensorators in turn followed by the composition isomorphism on each tensor factor. The proof cancels the comparison `tensorIsoTensorModules`, rewrites with `pullbackCotensorator_comp_tensorIso` and naturality, and ends with `pullbackCompIso_hom_app_tensorModules`. The definition `tensorModulesRightUnitor` uses the right unitor for the tensor of a scheme module with the structure module. The module docstring also lists the left-whiskering case, the invertibility of the cotensorator, its compatibility with the identity law, the associator and the unitors, and the other constraints of the tensor product sheaf; these are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/TensorSheafSpellingIso/Strict.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 57 declarations of the source file 9 are kept. The 48 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- The one reference to EGA or SGA that the source writes as an attribute of that library belongs to a declaration left out.
