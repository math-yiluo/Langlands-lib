# Source naturality for global sections and derived currying

Module `StacksFrontier.CategoryTheory.Sites.Cohomology.InternalHom.DerivedCurrySourceNaturality`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a ringed site `X = (C, O)` (universes `RingedSite.{u, u, u}`, with sheafification of abelian sheaves satisfying `WEqualsLocallyBijective`, additivity of the sheaf tensor product in each variable and existence of all total tensor complexes), the file proves that the identification `derivedSheafHomGlobalSectionsEquiv` of the degree-zero global hypercohomology of `RSheafHom(L, M)` with `Hom_{D(O)}(L, M)` (Stacks 08JA), and the tensor–internal-Hom bijection `derivedCurryHomEquiv` (Stacks 08J8), are natural in the source variable.

- `derivedHomGlobalMap X u v`: the map induced on degree-zero global hypercohomology of the derived internal Hom by `u : L' ⟶ L` and `v : M ⟶ M'`; `derivedHomGlobalMap_comp` shows it composes.
- `derivedHomGlobalSectionsComparison X A I`: for a K-injective complex `I` with K-injective internal Hom complex, the identification of that hypercohomology with the degree-zero cohomology of the global sections of the internal Hom complex; it is natural for morphisms of complexes (`derivedHomGlobalSectionsComparison_naturality`).
- `derivedSheafHomGlobalSectionsEquivOfKFlat_naturality`: at K-flat sources `A`, `A'` and K-injective targets `I`, `I'`, the identification carries the map induced by morphisms of complexes `k : A' ⟶ A`, `m : I ⟶ I'` to `f ↦ Q(k) ≫ f ≫ Q(m)`; `derivedSheafHomGlobalSectionsEquivOfKFlat_naturality_derived` extends the source clause to any `g : Q(A') ⟶ Q(A)` in `D(O)`.
- `derivedSheafHomGlobalSectionsEquiv_naturality_source`: for arbitrary `u : A' ⟶ A` in `D(O)`, the identification carries `derivedHomGlobalMap X u (𝟙 W)` to precomposition with `u`.
- `derivedCurryHomEquiv_naturality_source`: `derivedCurryHomEquiv X A' B Z (u ≫ h) = (u ⊗ 1_B) ≫ derivedCurryHomEquiv X A B Z h`.

The model-level naturality composes the naturality of the three comparisons for morphisms of complexes. The derived version writes `g` as a right fraction through a complex `B`, replaces `B` by a K-flat resolution, applies the model-level result to both legs and cancels the invertible denominator. The statement at arbitrary objects holds because the identification is, by definition, the model-level one conjugated by the comparisons with the chosen K-flat and K-injective representatives (`derivedSheafHomGlobalSectionsEquiv_eq_globalMap`). For 08J8, `derivedCurryIso_natural_fst` and `derivedCurryGlobalEquiv_naturality_source` transport the source clause of the currying isomorphism to global hypercohomology, and the 08JA naturality finishes.

Only the source variable is treated here.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [08JA](https://stacks.math.columbia.edu/tag/08JA) | `derivedSheafHomGlobalSectionsEquiv_naturality_source` | global sections, naturality in the source variable |
| [08J8](https://stacks.math.columbia.edu/tag/08J8) | `derivedCurryHomEquiv_naturality_source` | the tensor-internal-Hom bijection is natural in the source variable |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Cohomology/InternalHom/DerivedCurrySourceNaturality.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
