# Deriving an adjunction with exact left adjoint

Module `StacksFrontier.AlgebraicGeometry.DerivedTildeEquivalence.DerivedAdjunction`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For an adjunction `F ⊣ G` of additive functors between abelian categories, `homotopyAdjunction` applies it degreewise to integer-indexed cochain complexes and descends to the homotopy categories. Its unit at a complex is represented by the degreewise underived unit.

Suppose `F` preserves finite limits and finite colimits and `LF` is identified with the induced functor on derived categories. Suppose `RG`, with a natural transformation `β`, is a right derived functor of `G` on homotopy categories along the quasi-isomorphisms, and every complex in the target of `F` has a quasi-isomorphism into a K-injective complex. Then `derivedAdjunction` gives `LF ⊣ RG` on the unbounded derived categories, by Mathlib's `Adjunction.derived` applied to `homotopyAdjunction`. Exactness of `F` makes `LF` and `LF ⋙ RG` left derived functors (`isLeftDerivedFunctor_leftDerivedFactorsQh` and its `_comp` variant), and `isRightDerivedFunctor_comp_leftDerived` shows that `RG ⋙ LF` is still right derived, by the absoluteness of right derived functors computed by K-injective resolutions.

The lemmas `derivedAdjunction_unit_app_Qh` and `derivedAdjunction_unit_app_Q` specify the unit on objects presented by a homotopy class of complexes or by a complex itself: on `Q(M)`, followed by `RG` of the comparison `leftDerivedFactorsQ`, it is the degreewise unit of `F ⊣ G` followed by the comparison `rightDerivedComparisonQ` from `Q(G(K))` to `RG(Q(K))`.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/DerivedTildeEquivalence/DerivedAdjunction.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
