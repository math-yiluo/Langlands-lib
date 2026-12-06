# Target naturality for global sections and derived currying

Module `StacksFrontier.CategoryTheory.Sites.Cohomology.InternalHom.DerivedCurryTargetNaturality`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a ringed site `X = (C, O)` (universes `RingedSite.{u, u, u}`, under sheafification of abelian sheaves with `WEqualsLocallyBijective`, additivity of the sheaf tensor product in each variable and existence of all total tensor complexes), the file proves naturality in the target variable of the identification of Stacks 08JA and of the tensor–internal-Hom bijection of Stacks 08J8.

- `derivedSheafHomGlobalSectionsEquivOfKFlat_naturality_snd`: for a K-flat complex `A`, K-injective complexes `I`, `I'` and a morphism of complexes `m : I ⟶ I'`, the identification carries the map induced by `Q(m)` to postcomposition with `Q(m)`. `derivedSheafHomGlobalSectionsEquivOfKFlat_naturality_derived_snd` gives the same for any `g : Q(I) ⟶ Q(I')` in `D(O)`.
- `derivedSheafHomGlobalSectionsEquiv_naturality_target_globalMap`: for arbitrary objects and `v : W ⟶ W'` in `D(O)`, `derivedSheafHomGlobalSectionsEquiv` carries the map induced by `v` to postcomposition with `v`.
- `derivedCurryHomEquiv_naturality_target`: for `w : Z ⟶ Z'`, `derivedCurryHomEquiv X A B Z' (h ≫ RSheafHom(B, w)) = derivedCurryHomEquiv X A B Z h ≫ w`.

The first result is `derivedSheafHomGlobalSectionsEquivOfKFlat_naturality` with the identity in the source. For the derived version no fraction is needed: a morphism into the class of a K-injective complex is the class of a morphism of complexes (`exists_Q_map_eq_of_isKInjective`). The global statement is read at the chosen K-flat and K-injective representatives. For 08J8, `derivedCurryIso_natural_thd` and `derivedCurryGlobalEquiv_naturality_target` carry the target clause of the currying isomorphism to global hypercohomology, and the 08JA naturality finishes.

The module docstring also announces Stacks 08J8 bundled as an adjunction `- ⊗^L_O B ⊣ RSheafHom(B, -)`; that adjunction is not in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [08JA](https://stacks.math.columbia.edu/tag/08JA) | `derivedSheafHomGlobalSectionsEquiv_naturality_target_globalMap` | global sections, naturality in the target variable |
| [08J8](https://stacks.math.columbia.edu/tag/08J8) | `derivedCurryHomEquiv_naturality_target` | the tensor-internal-Hom bijection is natural in the target variable |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Cohomology/InternalHom/DerivedCurryTargetNaturality.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 9 declarations of the source file 7 are kept. The 2 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.RingedSite.derivedCurryHomEquiv_symm_naturality_target`, `AlgebraicGeometry.RingedSite.derivedTensorSheafHomAdjunction`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
