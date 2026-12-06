# Shift compatibility of transformations descended through localization

Module `StacksFrontier.CategoryTheory.Localization.LiftNatTransCommShift`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `L : C ⥤ D` be a localization functor for a class W of morphisms and let `F G : D ⥤ E`, where L, F and G commute with shifts by an additive monoid M. `Localization.liftNatTrans_compLeft_commShift`: if a transformation `τ : L ⋙ F ⟶ L ⋙ G` commutes with the shifts, then so does its descent `F ⟶ G` given by `Localization.liftNatTrans`. By extensionality along the localization it suffices to check the identity at objects `L.obj X`; there naturality of the descent along the shift isomorphism of L and the compatibility of τ with the shifts give the identity after precomposition with the isomorphism `F.map ((L.commShiftIso a).hom.app X)`, which is then cancelled.

`whiskerLeft_natTransLift`: for a quotient category by a relation r, restricting `Quotient.natTransLift r τ` along `Quotient.functor r` gives back τ; the two agree on each object by definition. `Iso.inv_eq_hom_of_hom_eq_inv`: for isomorphisms `e : X ≅ Y` and `z : Y ≅ X` with `e.hom = z.inv`, also `e.inv = z.hom`.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Localization/LiftNatTransCommShift.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
