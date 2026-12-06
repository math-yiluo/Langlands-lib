# Shift compatibility of derived natural transformations

Module `StacksFrontier.CategoryTheory.Functor.Derived.LeftDerivedNatTransCommShift`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `L : C ⥤ D` be a localization at `W`, and let `α' : L ⋙ LF' ⟶ F'` and `α : L ⋙ LF ⟶ F` be given with `LF` a left derived functor of `F`. Assume that `F`, `F'`, `L`, `LF`, `LF'` commute with the shift by an additive group `M` and that `α`, `α'` commute with the shifts. `leftDerivedNatTrans_commShift`: for `τ : F' ⟶ F` commuting with the shifts, the induced transformation `leftDerivedNatTrans LF' LF α' α W τ : LF' ⟶ LF` commutes with the shifts. The proof uses the uniqueness property `leftDerived_ext` for `LF` followed by a shift functor, which is again left derived since the shift is a right adjoint. After precomposition with `L` and composition with the shifted `α`, both composites agree by the defining factorization of the derived transformation and the shift compatibility of `α`, `α'` and `τ`.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Functor/Derived/LeftDerivedNatTransCommShift.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
