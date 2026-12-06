# Right derived values of a distinguished triangle

Module `StacksFrontier.CategoryTheory.Functor.Derived.Triangle.RightDerived`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

A distinguished triangle has a distinguished triangle of right derived values whenever values exist at two vertices. The file proves this for a shift-commuting triangulated functor F between pretriangulated categories and a saturated multiplicative system W compatible with the triangulation.

- `DerivedFunctorValues.solution_right` proves existence at the remaining vertex for each of the three pairs of vertices. Given any chosen right derived values at all three, it supplies maps forming a distinguished triangle. Each map satisfies the coprojection identity for every compatible square of denominators, with F's shift isomorphism in the identity for the connecting map.
- The private theorem `isRightDerivedValueAt_obj₃_of_dist` handles the first two vertices. Given their values and a map between them satisfying the denominator-square identities, every distinguished completion of that map supplies a value at the third vertex, with the other two maps satisfying the required identities.
- `isomorphisms_le_of_isSaturated` and `respectsIso_of_isSaturated` show that a saturated system contains all isomorphisms and respects composition with them.

The proof completes a compatible square of denominators and its chosen sections to morphisms of distinguished triangles. Over the filtered category of such denominator morphisms out of the new triangle, the three vertex projections are final. A five-lemma diagram chase on Hom, written in terms of transition maps, gives essential constancy at the third vertex and transports it back along its denominator. Rotation and shift invariance handle the other pairs, and uniqueness of derived values lets the constructed third vertex be replaced by any chosen value there.

This establishes the right-derived half of the triangle result. Its argument uses only pretriangulated structures, and the Hom chase needs no smallness hypothesis for forming colimits of Hom-sets.

Stacks Project Tag 05SC, with Tag 05R9 for the triangle index category, Tag 05PY (4) for the Hom criterion, Tag 05SA for maps of values and Tag 05SB for transport along denominators.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Functor/Derived/Triangle/RightDerived.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
