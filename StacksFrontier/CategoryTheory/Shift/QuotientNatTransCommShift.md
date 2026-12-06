# Detecting shift compatibility after a quotient

Module `StacksFrontier.CategoryTheory.Shift.QuotientNatTransCommShift`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `r` be a relation on the morphisms of `C` compatible with a shift by an additive monoid `M`. If a natural transformation `τ : G₁ ⟶ G₂` between shift-compatible functors out of `Quotient r` commutes with shifts after whiskering by the quotient functor, it already commutes with shifts (`NatTrans.commShift_of_whiskerLeft_quotientFunctor`). The quotient functor is surjective on objects, so the required component identity can be checked on objects before quotienting; there the two conditions differ by the image under `G₁` of the shift comparison of the quotient functor, an isomorphism that is cancelled.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Shift/QuotientNatTransCommShift.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
