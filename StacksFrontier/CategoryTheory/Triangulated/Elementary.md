# Splitting triangles, idempotents, and cohomological sequences

Module `StacksFrontier.CategoryTheory.Triangulated.Elementary`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a distinguished triangle `T` and a morphism `s : T.obj₃ ⟶ T.obj₂` with `s ≫ T.mor₂ = 𝟙`, the map `biprod.desc T.mor₁ s : T.obj₁ ⊞ T.obj₃ ⟶ T.obj₂` is an isomorphism (`isIso_biprod_desc_of_distTriang`). The proof maps the biproduct triangle of `T.obj₁` and `T.obj₃` to `T` by the identity on the outer objects, so the middle component is an isomorphism.

By `isIdempotentComplete_of_hasCountableProducts_or_coproducts`, a pretriangulated category is idempotent complete if every object has a countable power `∏_{n : ℕ} Z`, and also if every object has a countable copower. The proof applies the idempotent-splitting criteria of `StacksCore.CategoryTheory.Idempotents.Countable`, using that a split epimorphism has a kernel and a split monomorphism a cokernel, both obtained from distinguished triangles.

For an index type `I`, `shiftFunctor_preservesProductsCoproducts_and_productCoproductTriangle_distinguished` states that every shift preserves `I`-indexed products and coproducts; that a product of distinguished triangles is distinguished when the products of the three objects and of the shifted first objects exist; and that `∐ Xᵢ ⟶ ∐ Yᵢ ⟶ ∐ Zᵢ ⟶ (∐ Xᵢ)⟦1⟧` is distinguished when the three coproducts exist. The product case is Mathlib's `productTriangle_distinguished`; for coproducts the triangle is compared with a distinguished triangle on `∐ (T i).mor₁`, and the comparison map of third objects is shown to be an isomorphism by checking that composition with it is bijective.

For a `δ`-functor `G : 𝒜 ⥤ 𝒟` (structure `h`) from an abelian category and a homological functor `H : 𝒟 ⥤ ℬ` into an abelian category with an integer shift sequence, `DeltaFunctorStructure.isCohomologicalDeltaFunctor_comp_shift` assumes `H ⁻¹(G(A)) = 0` for every `A` and takes maps `δ` equal to the connecting maps of the homology sequence of `H`. It concludes that the `H ⁿ ∘ G`, `n ≥ 0`, are additive, that `H ⁰(G(A)) ⟶ H ⁰(G(B))` is a monomorphism, that the long sequence is exact at every place, and that `δ` is natural. The vanishing in degree −1 is used only for that monomorphism.

The module docstring also announces results that are not in the file: idempotent endomorphisms of triangles, uniqueness of morphisms of triangles, the nine diagram, and several splitting criteria.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [05QT](https://stacks.math.columbia.edu/tag/05QT) | `isIso_biprod_desc_of_distTriang` | (2): for any right inverse `s` of `g`, the map `f ⊕ s : X ⊕ Z ⟶ Y` is an isomorphism. |
| [05QW](https://stacks.math.columbia.edu/tag/05QW) | `isIdempotentComplete_of_hasCountableProducts_or_coproducts` |  |
| [0CRG](https://stacks.math.columbia.edu/tag/0CRG) | `shiftFunctor_preservesProductsCoproducts_and_productCoproductTriangle_distinguished` |  |
| [05SR](https://stacks.math.columbia.edu/tag/05SR) | `isCohomologicalDeltaFunctor_comp_shift` |  |
| [05SQ](https://stacks.math.columbia.edu/tag/05SQ) | `CategoryTheory.Functor.map_distinguished_iff` |  |
| [014B](https://stacks.math.columbia.edu/tag/014B) | `CategoryTheory.Pretriangulated.distinguished_cocone_triangle` | existence of a distinguished triangle on a morphism |
| [014B](https://stacks.math.columbia.edu/tag/014B) | `CategoryTheory.Pretriangulated.exists_iso_of_arrow_iso` | uniqueness up to a (nonunique) isomorphism of triangles |
| [05QR](https://stacks.math.columbia.edu/tag/05QR) | `CategoryTheory.Pretriangulated.Triangle.distinguished_iff_of_isZero₃` | (1) ⟺ (2) |
| [05QR](https://stacks.math.columbia.edu/tag/05QR) | `CategoryTheory.Pretriangulated.Triangle.isZero₃_iff_isIso₁` | (1) ⟺ (3) |
| [05QR](https://stacks.math.columbia.edu/tag/05QR) | `CategoryTheory.Pretriangulated.Triangle.isZero₃_of_isIso₁` | (1) ⟹ (3) |
| [05QT](https://stacks.math.columbia.edu/tag/05QT) | `CategoryTheory.Pretriangulated.binaryBiproductTriangle_distinguished` | (3): for any objects `X'`, `Z'` the triangle `(X', X' ⊕ Z', Z', (1, 0), (0, 1), 0)` is distinguished. |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Triangulated/Elementary.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 45 declarations of the source file 17 are kept. The 28 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- Renamed, the source's name being declared elsewhere as well (`licenses/Stacks/STX-RENAMES.tsv.md`): `CategoryTheory.Pretriangulated.coproductTriangle_distinguished` is `CategoryTheory.Pretriangulated.stacks_coproductTriangle_distinguished` here.
- 1 command that is not a declaration is left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
