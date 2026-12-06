# Equivalence of derived evaluation and transpose comparisons

Module `StacksFrontier.CategoryTheory.Sites.Cohomology.InternalHom.StrictlyPerfectHomComparisonEvaluation`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `B` be K-flat and let `σ : Q(SheafHom(B, C)) ⟶ RSheafHom(QB, QC)` be an arbitrary morphism of `D(O)`, standing for a proposed comparison. `comparisonRight_comp_curryHomEquiv` rewrites the class of the ordinary transpose of `f : A ⟶ SheafHom(B, C)` after the right K-flat tensor comparison as the tensor of `Q(f)` followed by the ordinary evaluation comparison. `derivedCurryHomEquiv_Q_map_comp` gives the analogous decomposition for the derived transpose of `Q(f) ≫ σ`.

Thus `curryingSquare_of_evaluationSquare` derives the transpose square from the equality comparing the two evaluations. Conversely, `evaluationSquare_of_curryingSquare` recovers the evaluation square from the transpose square if `Q(f)` is an isomorphism, by cancellation of its tensor with the identity. These implications do not establish either square for an arbitrary choice of `σ`. The module docstring also announces the reduction at the chosen K-flat resolution of `SheafHom(B, C)`, which is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Cohomology/InternalHom/StrictlyPerfectHomComparisonEvaluation.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 6 declarations of the source file 5 are kept. The 1 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.RingedSite.evaluationSquare_of_curryingSquare_kFlatResolution`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
