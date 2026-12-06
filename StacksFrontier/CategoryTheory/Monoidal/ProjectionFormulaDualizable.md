# Projection formula and adjoint comparison for dual pairs

Module `StacksFrontier.CategoryTheory.Monoidal.ProjectionFormulaDualizable`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `F : C ⥤ D` be a monoidal functor between monoidal categories (`F.Monoidal`) with a right adjoint G, `adj : F ⊣ G`. `MonoidalProjectionFormula.projectionFormulaMap adj E K : K ⊗ G.obj E ⟶ G.obj (F.obj K ⊗ E)` is the adjoint transpose of the comparison `δ F K (G.obj E) : F.obj (K ⊗ G.obj E) ⟶ F.obj K ⊗ F.obj (G.obj E)` followed by `F.obj K` tensored with the counit at E (`map_projectionFormulaMap_comp_counit`). The naturality lemmas treat each variable. `whiskerLeft_projectionFormulaMap_comp` gives compatibility with tensoring successive factors, and `projectionFormulaMap_unit` the unital identity, both by adjunction extensionality and the coherence of F.

For an exact pairing of K and K′ (K′ a right dual of K), `muNatTrans F K'` is the tensor comparison `F(K′) ⊗ F(-) ⟶ F(K′ ⊗ -)`, an isomorphism. `conjugateEquiv_muNatTrans_app` identifies its conjugate, for the adjunctions obtained by composing adj with tensoring by K and K′, with the projection-formula map at K; the coherence behind this is `coevaluation_tensorator`. Hence `isIso_projectionFormulaMap_of_exactPairing`: the map is invertible at K for every E.

If G also has a right adjoint a, `adj' : G ⊣ a`, and the projection-formula maps are assumed invertible at all objects, `comparison adj adj' K L : F.obj K ⊗ a.obj L ⟶ a.obj (K ⊗ L)` is the transpose of the inverse projection-formula map followed by K tensored with the counit of `G ⊣ a`. `isIso_comparison_of_exactPairing` proves it invertible when K has a right dual K′: by `conjugateEquiv_projectionFormulaNatTrans_app` it is the conjugate of the projection-formula map at K′, the identification resting on the left inverse `projectionFormulaMap_comp_inverse`.

The module docstring states the second result for a K whose right dual itself has a right dual; the theorem assumes instead that the projection-formula map is invertible everywhere.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Monoidal/ProjectionFormulaDualizable.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
