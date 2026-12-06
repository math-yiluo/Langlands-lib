# Reflecting and descending shift compatibility of natural transformations

Module `StacksFrontier.CategoryTheory.Triangulated.ConnectingMorphismNatTrans`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For categories with shifts by an additive monoid, `natTransCommShift_of_whiskerRight` reflects shift compatibility along postcomposition with a faithful shift-compatible functor, by applying faithfulness to the shifted component equation. `natTransCommShift_of_whiskerLeft` reflects it along precomposition with a shift-compatible functor surjective on objects by equality. The versions ending in `_eq` allow conjugating the whiskered map by shift-compatible isomorphisms. `natTransCommShift_lift` and `natTransCommShift_liftComp` apply the faithful-inclusion case to lifts to shift-stable full subcategories.

Let `L : C ⥤ D` be a localization at a class compatible with shifts by an additive group and let `α : F ⟶ L ⋙ RF` exhibit `RF` as a right derived functor. If the functors commute with shifts and both `α` and `β : F ⟶ L ⋙ G` are compatible, `natTransCommShift_rightDerivedDesc` proves compatibility for the unique descent `RF ⟶ G`. The proof compares the two shifted composites after restriction along `L` and uses the universal uniqueness of the shifted derived functor.

The module docstring also announces that such transformations commute with the connecting morphisms of a homology sequence; that result is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Triangulated/ConnectingMorphismNatTrans.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 8 declarations of the source file 7 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.Triangulated.homologySequenceδ_natTrans`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
