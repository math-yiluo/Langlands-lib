# Shift compatibility of the left-derived counit

Module `StacksFrontier.CategoryTheory.Functor.Derived.LeftDerivedCounitCommShift`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `L : C ⥤ H` be a localization at a class `W` compatible with the shift by an additive group `M`, let `F : C ⥤ D` and `L` commute with the shift, and let `α : L ⋙ LF ⟶ F` exhibit `LF` as a left derived functor of `F`. `IsLeftDerivedFunctor.natTrans_commShift`: when `LF` carries the shift structure of `StacksDraft.PseudoCoherence.leftDerivedCommShift`, the counit `α` commutes with the shifts (`NatTrans.CommShift α M`). The proof passes to opposite categories, where the counit becomes the unit of a right derived functor, uses the right-derived shift compatibility, and translates the equality back.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Functor/Derived/LeftDerivedCounitCommShift.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
