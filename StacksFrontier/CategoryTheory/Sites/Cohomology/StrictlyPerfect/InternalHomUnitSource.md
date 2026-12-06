# Internal Hom from a single trivialized term

Module `StacksFrontier.CategoryTheory.Sites.Cohomology.StrictlyPerfect.InternalHomUnitSource`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let E be concentrated in degree k (E^p = 0 for p ≠ k), with an isomorphism e : E^k ≅ O and d^k = 0, both stated as hypotheses. Evaluation at the unit section, `homUnitEvaluation`, identifies degree n of SheafHom(E,F) with F in degree k+n; `unitOverHomEquiv` says that a morphism out of O|_U is determined by the image of 1. The evaluation is an isomorphism of module sheaves (`homUnitEvaluation_isIso`, `homUnitEvaluationIso`); `homUnitEvaluation_d` relates it to the target differential, and it is natural in F (`homUnitEvaluation_naturality`). The short-complex isomorphism in consecutive degrees (`homUnitShortComplexIso`) then yields `homMap_quasiIso_of_unit`: a quasi-isomorphism of targets induces a quasi-isomorphism of internal Hom complexes. This supplies the rank-one, single-degree case of the more general finite-free-summand result.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Cohomology/StrictlyPerfect/InternalHomUnitSource.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
