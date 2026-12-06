# Postcomposition of total right derived functors by exact functors

Module `StacksFrontier.Algebra.Homology.DerivedCategory.PostcomposedTotalRightDerived`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let A be Grothendieck abelian and B₁,B₂ abelian, with chosen derived categories. For F : A ⥤ B₁ additive and G : B₁ ⥤ B₂ additive exact, `totalRightDerivedMapDerivedCategoryIso` identifies total right derivation of F ⋙ G with total right derivation of F followed by the degreewise derived action of G. The comparison `mapDerivedCategorySourceIso` identifies the underlying localized homotopy functors before derivation. The postcomposed comparison satisfies the right derived universal property, so uniqueness gives the natural isomorphism. Exactness is required of G, not F.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Homology/DerivedCategory/PostcomposedTotalRightDerived.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
