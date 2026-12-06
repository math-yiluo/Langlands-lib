# The triangulated subcategory of K-flat complexes

Module `StacksFrontier.CategoryTheory.Sites.Cohomology.KFlat.TriangulatedSubcategory`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `R` be a sheaf of commutative rings on a site, with `HasSheafify J AddCommGrpCat` and `J.WEqualsLocallyBijective AddCommGrpCat`; for the K-flat part, the sheaf tensor product is also assumed additive in each variable and every pair of complexes to admit a total tensor complex. The object property `kFlatObjects` singles out the K-flat objects of the homotopy category of module sheaves (`HomotopyModules`). The criterion `kFlatObjects_iff` says that an object is K-flat if and only if it belongs to the preimage `acyclicTensorPreimage M` of the acyclic subcategory under `K ↦ Tot(M ⊗ K)` for every acyclic complex `M`. These fixed-factor functors are triangulated. Intersecting the preimages gives stability under shifts, inclusion of zero, and two-out-of-three for distinguished triangles, packaged by `kFlatObjects_isTriangulated`. The property is also invariant under isomorphisms in the homotopy category (`kFlatObjects_isClosedUnderIsomorphisms`).

The file proves that the quasi-isomorphisms of the homotopy category are saturated and compatible with the triangulation (`quasiIso_isSaturated_and_isCompatibleWithTriangulation`, as the morphisms inverted by all shifts of the degree-zero homology functor), and defines the quasi-isomorphisms between K-flat complexes (`kFlatQuasiIso`) and the inclusion of the K-flat subcategory as a morphism of localizers (`kFlatLocalizer`). This does not itself identify its localization with the derived category.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [07A3](https://stacks.math.columbia.edu/tag/07A3) | `kFlatObjects_isTriangulated` | two out of three in a distinguished triangle |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Cohomology/KFlat/TriangulatedSubcategory.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 11 declarations of the source file 10 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.SheafOfModules.kFlatObjects_as`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
