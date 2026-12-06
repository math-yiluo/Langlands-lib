# Naturality of derived currying in all three objects

Module `StacksFrontier.CategoryTheory.Sites.Cohomology.InternalHom.DerivedCurryingNaturality`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a ringed site `X = (C, O)` (universes `RingedSite.{u, u, u}`, under sheafification of abelian sheaves with `WEqualsLocallyBijective`, additivity of the sheaf tensor product in each variable and existence of all total tensor complexes), the file proves that the derived currying isomorphism `derivedCurryIso : RSheafHom(K, RSheafHom(L, M)) ≅ RSheafHom(K ⊗ᴸ L, M)` is natural in `K`, `L`, `M` and agrees with the currying isomorphism of complexes on suitable representatives.

- `iteratedHomFunctor` and `tensorHomFunctor`: the two sides as functors on `D(O)ᵒᵖ × D(O)ᵒᵖ × D(O)`.
- `iteratedHomRepresentativeIso`, `tensorHomRepresentativeIso`, `representativeCurryingIso`: for complexes `K`, `L`, `I` with `L` K-flat and `I` K-injective, the identifications of the two sides with the classes of `SheafHom(K, SheafHom(L, I))` and `SheafHom(Tot(K ⊗ L), I)`, and the currying isomorphism of complexes read between them.
- `model_currying_natural`: on triples of such complexes, the comparison is natural for arbitrary morphisms of `D(O)`.
- `derivedCurryNatIso`: a natural isomorphism `iteratedHomFunctor X ≅ tensorHomFunctor X`, with `derivedCurryNatIso_hom_app` stating that its component at `(K, L, M)` is `derivedCurryIso X K L M`.
- `derivedCurryIso_natural`: for `k : K' ⟶ K`, `l : L' ⟶ L`, `m : M ⟶ M'` in `D(O)`, the naturality square of `derivedCurryIso` commutes.
- `derivedCurryIso_eq_representativeCurryingIso` and `derivedCurryIso_comparison`: for complexes `A`, `B`, `I` with `B` K-flat and `I` K-injective, `derivedCurryIso` at their classes is the class of the currying isomorphism of complexes, read through the two identifications.

Naturality is first proved for morphisms of complexes between model triples. For an arbitrary morphism of `D(O)`, each component is written as a fraction, the middle apex is replaced by a K-flat resolution and the target apex by a K-injective resolution, and the invertible denominator is cancelled. `NatIso.ofModels` then extends the comparison to all triples, using the same chosen models (`chosenModel`) from which `derivedCurryIso` is built.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [08J9](https://stacks.math.columbia.edu/tag/08J9) | `derivedCurryNatIso` | functoriality in all three objects |
| [08J9](https://stacks.math.columbia.edu/tag/08J9) | `derivedCurryIso_natural` | functoriality in all three objects |
| [08J9](https://stacks.math.columbia.edu/tag/08J9) | `derivedCurryIso_comparison` | comparison with currying of complexes |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 6 I 7.4 | `derivedCurryNatIso` | first isomorphism |
| SGA | 6 I 7.4 | `derivedCurryIso_natural` | functoriality, 1st iso |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Cohomology/InternalHom/DerivedCurryingNaturality.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 2 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
