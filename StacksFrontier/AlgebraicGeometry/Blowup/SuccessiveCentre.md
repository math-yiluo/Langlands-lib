# Combining successive admissible blowup centres

Module `StacksFrontier.AlgebraicGeometry.Blowup.SuccessiveCentre`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let Y be quasi-compact and quasi-separated, U ⊆ Y open, I a centre on Y whose closed immersion is of finite presentation and whose support is disjoint from U, and Z' such a centre on the blowup b : Bl_I(Y) ⟶ Y, disjoint from b⁻¹(U). Given a term of `SecondCentreFactorization`, which is an explicit hypothesis, `Stacks.Blowup.exists_centre_of_successive` supplies a centre K on Y with closed immersion of finite presentation and support disjoint from U, such that Supp K = Supp I ∪ b(Supp Z') and the composite Bl_{Z'}(Bl_I(Y)) ⟶ Y is isomorphic over Y to Bl_K(Y) ⟶ Y. The factorization gives an ideal J of finite type on Y related to Z' by inverse image; K = I · J, whose support and blowup are given by `supportSet_mul_eq_union_image` and `nonempty_blowUpCompositionIso`.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Blowup/SuccessiveCentre.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
