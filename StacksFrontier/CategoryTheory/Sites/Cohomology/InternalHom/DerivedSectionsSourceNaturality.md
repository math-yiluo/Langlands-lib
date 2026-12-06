# Contravariant naturality of global derived Hom sections

Module `StacksFrontier.CategoryTheory.Sites.Cohomology.InternalHom.DerivedSectionsSourceNaturality`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `X` be a ringed site whose topology admits sheafification of abelian groups and satisfies `WEqualsLocallyBijective`. The global identification H⁰(RΓ RSheafHom(L,M)) ≃ Hom(L,M) carries the action of a map L′ → L to precomposition, for arbitrary objects and arbitrary morphisms in the derived category. The theorem `derivedSheafHomGlobalSectionsEquiv_naturality_source_homologyMap` gives this statement. `derivedSheafHomGlobalSectionsEquivOfKFlat_naturality_source` is the same clause at given K-flat complexes A, A′ and a K-injective complex I, for an arbitrary morphism Q(A′) → Q(A), and `globalSectionsKInjectiveIso_naturality_complexMap` says that the comparison of global sections with derived global sections on K-injective complexes is natural for morphisms of complexes. `derivedSheafHomGlobalSectionsEquivOfKInjectiveHom_naturality_source` is the clause for the class of a chain map `A′ ⟶ A` when both internal Hom complexes into the K-injective `I` are K-injective; `derivedSheafHomGlobalSectionsEquivOfKInjectiveHom_apply_comparisons` and `derivedSheafHomGlobalSectionsEquiv_apply_assoc` unfold the two identifications into their constituent comparisons (both by `rfl`).

The proof first compares the three model-level identifications on maps of complexes. For K-flat source models, the property survives composition and inversion of isomorphisms. A fraction can therefore be handled by replacing its apex by a K-flat resolution. The arbitrary-object comparison is transported through the chosen model isomorphisms, without assuming a functorial choice of the models.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [08JA](https://stacks.math.columbia.edu/tag/08JA) | `derivedSheafHomGlobalSectionsEquiv_naturality_source_homologyMap` | global sections, naturality in the source |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Cohomology/InternalHom/DerivedSectionsSourceNaturality.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
