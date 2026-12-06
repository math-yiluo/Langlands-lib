# Covariant naturality of global derived Hom sections

Module `StacksFrontier.CategoryTheory.Sites.Cohomology.InternalHom.DerivedSectionsTargetNaturality`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `X` be a ringed site whose topology admits sheafification of abelian groups and satisfies `WEqualsLocallyBijective`. The theorem `derivedSheafHomGlobalSectionsEquiv_naturality_target` identifies the map on H⁰ of derived global sections of RSheafHom(L,−) induced by an arbitrary morphism M → M′ of the derived category with postcomposition on the derived Hom group. It and its K-flat form `derivedSheafHomGlobalSectionsEquivOfKFlat_naturality_target` are stated under the file's further section hypotheses that the sheaf tensor product is additive in each variable and that the tensor bicomplex of any two complexes exists; these enter through the K-flat identification and the K-injectivity of the internal Hom complex out of a K-flat complex.

The proof establishes the comparison first for chain maps into K-injective targets (`derivedSheafHomGlobalSectionsEquivOfKInjectiveHom_naturality_target`). Every morphism of the derived category into the class of a K-injective complex is the class of a chain map, so this gives the K-flat form, and transport along the model isomorphisms gives the general result.

The module docstring also announces the naturality of the identification H⁰(C, Z) = Hom(O, Z) and of the map of Stacks 08JD; these results are not in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [08JA](https://stacks.math.columbia.edu/tag/08JA) | `derivedSheafHomGlobalSectionsEquiv_naturality_target` | global sections, naturality in the target |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Cohomology/InternalHom/DerivedSectionsTargetNaturality.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 9 declarations of the source file 7 are kept. The 2 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.RingedSite.derivedStructureSheafGlobalSectionsEquiv_naturality`, `AlgebraicGeometry.RingedSite.derivedTensorDualGlobalSectionsMap_naturality`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
