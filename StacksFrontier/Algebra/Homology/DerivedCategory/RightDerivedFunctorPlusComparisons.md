# Comparisons for bounded below right derived functors

Module `StacksFrontier.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlusComparisons`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For additive functors F and G between preadditive categories, a natural isomorphism F ≅ G induces `mapHomotopyCategoryNatIso` and `mapHomotopyCategoryPlusNatIso`. The bounded below comparison uses the fully faithful inclusion. For abelian categories with chosen derived categories and enough injectives in the source, uniqueness of right derivation gives `stacksRightDerivedFunctorPlusNatIso`.

For composable additive functors F : A → B and G : B → C of abelian categories, with chosen derived categories and enough injectives in A and B, assume `G.stacksRightAcyclic (F.obj I)` for every injective I. The acyclicity criterion `isIso_iff_rightAcyclic_obj_injective` (Stacks 015M, from another module) makes the canonical map `rightDerivedFunctorPlusComp F G` : R(G∘F) → RG∘RF invertible (`isIso_rightDerivedFunctorPlusComp_of_rightAcyclic`), yielding the isomorphism `stacksRightDerivedFunctorPlusCompIsoOfRightAcyclic`. F need not preserve injectives.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Homology/DerivedCategory/RightDerivedFunctorPlusComparisons.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- Renamed, the source's name being declared elsewhere as well (`licenses/Stacks/STX-RENAMES.tsv.md`): `CategoryTheory.Functor.rightDerivedFunctorPlusCompIsoOfRightAcyclic` is `CategoryTheory.Functor.stacksRightDerivedFunctorPlusCompIsoOfRightAcyclic` here; `CategoryTheory.Functor.rightDerivedFunctorPlusNatIso` is `CategoryTheory.Functor.stacksRightDerivedFunctorPlusNatIso` here.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
