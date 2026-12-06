# Finite factorization and classical generators

Module `StacksFrontier.CategoryTheory.Triangulated.CompactObjects.CompactGenerators`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let the `E i` be compact objects of a triangulated category with coproducts in its morphism universe. Suppose `X 0` is a coproduct of shifts of the `E i`, and at each stage there is a distinguished triangle `Y n ⟶ X n ⟶ X (n+1) ⟶ (Y n)⟦1⟧` with `Y n` also such a coproduct. `exists_fac_triangEnvelope_of_isCompactObject` factors every map `C ⟶ X n` with `C` compact through the triangulated envelope of a single finite direct sum `∐ i ∈ s, E i`. Finite support proves the initial case; completing maps of distinguished triangles gives the induction, combining the finite index sets.

`triangEnvelope_eq_isCompactObject_of_isWeakTriangulatedGenerator_ofObj` assumes a nonempty family of compact `E i` whose shifts detect zero objects and identifies its triangulated envelope with the compact objects. The identity of a compact object factors through a stage of its cell tower and then through a finite envelope, realizing it as a retract of an object in the envelope. Conversely, compactness is stable under the operations generating the envelope.

`isWeakTriangulatedGenerator_iff_triangEnvelope_eq_isCompactObject_and_isCompactlyGenerated`: a compact object `E` is a weak generator if and only if its triangulated envelope is exactly the compact objects and the category is `IsCompactlyGenerated`. The forward direction is the one-member case of the family result; for the converse, an object right orthogonal to the shifts of `E` is right orthogonal to the shifts of every object of the envelope, in particular of a compact generating family, hence zero.

On the way, `preservesColimitsOfShape_discrete_of_isCompactObject` reads compactness of `K` as preservation of coproducts by `Hom(K, -)`, and `AddCommGrpCat.exists_ι_apply_eq` shows that every element of a filtered colimit of abelian groups comes from a stage.

References: Stacks Tags [09SP](https://stacks.math.columbia.edu/tag/09SP) and [09SR](https://stacks.math.columbia.edu/tag/09SR).

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [09SP](https://stacks.math.columbia.edu/tag/09SP) | `exists_fac_triangEnvelope_of_isCompactObject` |  |
| [09SR](https://stacks.math.columbia.edu/tag/09SR) | `isWeakTriangulatedGenerator_iff_triangEnvelope_eq_isCompactObject_and_isCompactlyGenerated` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Triangulated/CompactObjects/CompactGenerators.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 27 declarations of the source file 23 are kept. The 4 left out are not needed by the results for which the extract is made: `CategoryTheory.ObjectProperty.forall_shift_hom_eq_zero_iff_of_hasZeroMorphisms`, `CategoryTheory.ObjectProperty.forall_sigma_hom_eq_zero_iff`, `CategoryTheory.ObjectProperty.isWeakTriangulatedGenerator_ofObj_iff`, `CategoryTheory.ObjectProperty.rightOrthogonal_shiftClosure_iff_of_hasZeroMorphisms`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
