# Extending the projection formula from shifted compact generators

Module `StacksFrontier.CategoryTheory.Monoidal.PullbackComparisonDevissage`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `F : C ⥤ D` be a monoidal functor with right adjoint G, `adj : F ⊣ G`. `CategoryTheory.MonoidalProjectionFormula.projectionFormulaNatTransLeft adj M` is the projection-formula map `K ⊗ G.obj M ⟶ G.obj (F.obj K ⊗ M)`, natural in K.

`isIso_projectionFormulaMap` (Tag 08EU): let C and D be pretriangulated, C with coproducts, and let `E : ι → C` (`ι : Type v₁`) be compact objects (`StacksIsCompactObject`) whose shifts have right duals, such that every object right orthogonal to their shifts is zero. If both sides, as functors of K, commute with shifts, are triangulated and preserve coproducts indexed by `Type v₁`, the map is invertible at every K.

For `adj' : G ⊣ a` and all projection-formula maps invertible, `comparisonUnit adj adj' : F ⋙ tensorRight (a.obj (𝟙_ C)) ⟶ a` is `comparison adj adj' K (𝟙_ C)` followed by `a.map (ρ_ K).hom`. It is invertible at an object with a right dual (`isIso_comparisonUnit_app_of_exactPairing`) and, under the same hypotheses on its two sides, everywhere (`isIso_comparisonUnit_app`, Tag 0A9U).

Both proofs apply the dévissage `isIso_app_of_isCompactlyGenerated_of_forall_shift` to invertibility at the dualizable shifted generators.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Monoidal/PullbackComparisonDevissage.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
