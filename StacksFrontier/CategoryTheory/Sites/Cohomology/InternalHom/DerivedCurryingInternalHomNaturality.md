# Dinaturality in the middle variable of derived currying

Module `StacksFrontier.CategoryTheory.Sites.Cohomology.InternalHom.DerivedCurryingInternalHomNaturality`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a ringed site `X = (C, O)` (universes `RingedSite.{u, u, u}`, under sheafification of abelian sheaves with `WEqualsLocallyBijective`, additivity of the sheaf tensor product in each variable and existence of all total tensor complexes), the file proves the clause of Stacks 08J8 in the middle variable `B` of the tensor–internal-Hom bijection `derivedCurryHomEquiv : (A ⟶ RSheafHom(B, Z)) ≃+ (A ⊗ᴸ B ⟶ Z)`. Since `B` is contravariant inside `RSheafHom(B, Z)` and covariant in `A ⊗ᴸ B`, the clause is a dinaturality identity.

- `derivedCurryIso_natural_internalHom`: for `v : B' ⟶ B`, the derived currying isomorphism `derivedCurryIso` intertwines the map `RSheafHom(A, RSheafHom(B, Z)) ⟶ RSheafHom(A, RSheafHom(B', Z))` induced by `v` with the map `RSheafHom(A ⊗ᴸ B, Z) ⟶ RSheafHom(A ⊗ᴸ B', Z)` induced by `1 ⊗ v`. It is `derivedCurryIso_natural` with identities in the first and last variables.
- `derivedCurryHomEquiv_dinaturality`: for `v : B' ⟶ B` and `h : A ⟶ RSheafHom(B, Z)`, `derivedCurryHomEquiv X A B' Z (h ≫ RSheafHom(v, Z)) = (1_A ⊗ v) ≫ derivedCurryHomEquiv X A B Z h`.

The proof writes `h` as the image of a global hypercohomology class under the identification of Stacks 08JA, expresses `derivedCurryHomEquiv` on both sides by `derivedCurryHomEquiv_globalSections_homologyMap`, applies the first result on global hypercohomology, and uses the naturality of the 08JA identification in its target variable at the left end and in its source variable at the right end.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [08J8](https://stacks.math.columbia.edu/tag/08J8) | `derivedCurryHomEquiv_dinaturality` | dinaturality of the bijection of morphism groups in the internal-Hom variable |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Cohomology/InternalHom/DerivedCurryingInternalHomNaturality.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
