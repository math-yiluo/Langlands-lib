# The isomorphism locus without shift compatibility of the transformation

Module `StacksFrontier.Homology.Devissage.IsoLocusOfNatTrans`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a natural transformation `τ : F ⟶ G` of exact functors between pretriangulated categories, `isoLocus τ` consists of the `X` for which `τ.app (X⟦n⟧)` is invertible for every integer `n`. The transformation itself need not commute with shifts. `isIso_app_obj₃_of_isIso_shift` transfers invertibility to the third term of a distinguished triangle from the first two and their shifts by one, by a Hom exact-sequence chase and the Yoneda criterion. Applying it to shifted triangles gives `isoLocus_obj₃`; `isoLocus_of_isColimit` establishes coproduct closure when both functors preserve the coproduct.

`isIso_app_of_isCompactlyGenerated_of_forall_shift` assumes that the source has coproducts indexed by types of its morphism universe `v`, a family of compact objects indexed by a type of that universe whose shifts have zero right orthogonal, and that both functors preserve these coproducts. If `τ` is invertible on every shift of each generator, the cell-tower construction and telescope triangles propagate this property to every object. Testing only each unshifted generator would not give the stated hypothesis.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Homology/Devissage/IsoLocusOfNatTrans.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
