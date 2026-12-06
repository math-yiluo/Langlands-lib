# Compact objects form a thick subcategory

Module `StacksFrontier.CategoryTheory.Triangulated.CompactObjects.ThickSubcategory`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

In a preadditive category, `StacksIsCompactObject` at size `w` tests bijectivity of `⨁ i, Hom(K, E i) → Hom(K, ∐ E)` for families indexed in `w` with existing coproducts. `cofanMap` defines the map for arbitrary legs; for a colimit cofan it is injective for any `K` and bijective for compact `K` in the tested size (`injective_cofanMap`, `bijective_cofanMap`).

The theorem `isClosedUnderIsomorphisms_isTriangulated_isSaturated_and_isIdempotentComplete_isCompactObject` gives a strictly full, saturated triangulated object property and idempotent-complete full subcategory in a pretriangulated category with the tested coproducts. The comparisons transport along retracts and shifts; in a distinguished triangle the exact Hom sequences and exact direct sums transfer bijectivity to the third term. Idempotents split in the ambient category using countable coproducts, and the retracts are compact. `isCompactObject_sigma` covers an existing finite coproduct of compact objects.

`isCompactObject_of_fullyFaithful` descends compactness along a fully faithful additive functor preserving the tested sums, and `isCompactObject_iff_isCompactObject_obj` gives invariance under additive equivalence. The cofan comparisons also transfer across additive adjunctions by naturality of the Hom isomorphisms. The compactness universe need not equal the morphism universe.

References: Stacks Tags [07LS](https://stacks.math.columbia.edu/tag/07LS) and [09QH](https://stacks.math.columbia.edu/tag/09QH).

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [07LS](https://stacks.math.columbia.edu/tag/07LS) | `StacksIsCompactObject` |  |
| [09QH](https://stacks.math.columbia.edu/tag/09QH) | `isClosedUnderIsomorphisms_isTriangulated_isSaturated_and_isIdempotentComplete_isCompactObject` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Triangulated/CompactObjects/ThickSubcategory.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 56 declarations of the source file 55 are kept. The 1 left out are not needed by the results for which the extract is made: `CategoryTheory.bijective_cofanMap_of_natIso`.
- Renamed, the source's name being declared elsewhere as well (`licenses/Stacks/STX-RENAMES.tsv.md`): `CategoryTheory.IsCompactObject` is `CategoryTheory.StacksIsCompactObject` here; `CategoryTheory.IsCompactObject.bijective_toAddMonoid_rightComp_sigmaι` is `CategoryTheory.StacksIsCompactObject.bijective_toAddMonoid_rightComp_sigmaι` here; `CategoryTheory.IsCompactObject.mk` is `CategoryTheory.StacksIsCompactObject.mk` here.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
