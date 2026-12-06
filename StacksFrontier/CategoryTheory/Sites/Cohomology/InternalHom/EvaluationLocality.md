# An isomorphism of total tensor complexes from one factor

Module `StacksFrontier.CategoryTheory.Sites.Cohomology.InternalHom.EvaluationLocality`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For an isomorphism e:B ≅ B′ of cochain complexes of module sheaves, `isIso_tensorTotalMap_hom_id` proves that the map Tot(B⊗A) → Tot(B′⊗A) induced by e and the identity of A is invertible. It specializes the isomorphism property of the total tensor bifunctor. No hypothesis on the ringed site is needed.

The module docstring announces that invertibility of the derived evaluation morphism is local on the site, and a criterion for the bidual map; these results are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Cohomology/InternalHom/EvaluationLocality.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 9 declarations of the source file 1 are kept. The 8 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.RingedSite.isIso_derivedBidual_iff`, `AlgebraicGeometry.RingedSite.isIso_derivedSheafHomEvaluation_iff_quasiIso_ofModels`, `AlgebraicGeometry.RingedSite.isIso_derivedSheafHomEvaluation_of_coversTop`, `AlgebraicGeometry.RingedSite.isIso_derivedSheafHomMap`, `AlgebraicGeometry.RingedSite.isIso_homMap`, `AlgebraicGeometry.RingedSite.isIso_homMap_hom_id`, `AlgebraicGeometry.RingedSite.isIso_iff_of_square`, `AlgebraicGeometry.RingedSite.quasiIso_restrictComplexMap_evaluationMap`.
- 5 commands that are not declarations are left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
