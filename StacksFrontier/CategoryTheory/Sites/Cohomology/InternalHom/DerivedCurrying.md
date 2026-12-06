# Derived currying on internal Homs and on morphism groups

Module `StacksFrontier.CategoryTheory.Sites.Cohomology.InternalHom.DerivedCurrying`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a ringed site `X = (C, O)` (universes `RingedSite.{u, u, u}`, under sheafification of abelian sheaves with `WEqualsLocallyBijective`, additivity of the sheaf tensor product in each variable and existence of all total tensor complexes) and objects `K`, `L`, `M` of `D(O)`, `derivedCurryIso` is an isomorphism `RSheafHom(K, RSheafHom(L, M)) ≅ RSheafHom(K ⊗ᴸ L, M)` in `D(O)`. It is built by replacing `L` by its chosen K-flat model `B` and `M` by its chosen K-injective model `I`: then `SheafHom(B, I)` is K-injective, so it represents `RSheafHom(L, M)` (`derivedSheafHomObjectsKFlatModelIso`); the total tensor complex of a representative of `K` with `B` represents `K ⊗ᴸ L` (`derivedTensorObjectsKFlatModelIso`); and the currying isomorphism of complexes connects the two sides. No K-flatness is asked of `K`.

`derivedCurryGlobalEquiv` is `derivedCurryIso` on degree-zero global hypercohomology, as an additive equivalence (`derivedCurryGlobalEquiv_apply`). Composing it with the identification `derivedSheafHomGlobalSectionsEquiv` on both sides gives `derivedCurryHomEquiv : (K ⟶ RSheafHom(L, M)) ≃+ (K ⊗ᴸ L ⟶ M)` (Tag 08J8). `derivedCurryHomEquiv_globalSections` and `derivedCurryHomEquiv_globalSections_homologyMap` (Tag 08J9) state that this bijection, applied to the image of a class `x`, is the identification of the image of `x` under the map induced by `derivedCurryIso`. Naturality of `derivedCurryIso` is not proved in this file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [08J8](https://stacks.math.columbia.edu/tag/08J8) | `derivedCurryHomEquiv` | the tensor-internal-Hom bijection of morphism groups |
| [08J9](https://stacks.math.columbia.edu/tag/08J9) | `derivedCurryHomEquiv_globalSections` | recovers the morphism-group bijection on H^0 |
| [08J9](https://stacks.math.columbia.edu/tag/08J9) | `derivedCurryHomEquiv_globalSections_homologyMap` | recovers the morphism-group bijection on H^0 |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Cohomology/InternalHom/DerivedCurrying.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
