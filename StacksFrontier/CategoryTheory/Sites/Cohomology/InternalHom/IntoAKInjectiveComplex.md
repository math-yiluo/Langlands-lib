# Degree-zero Hom cohomology into a K-injective complex

Module `StacksFrontier.CategoryTheory.Sites.Cohomology.InternalHom.IntoAKInjectiveComplex`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`homotopyHomDerivedCategoryEquiv` identifies maps K ⟶ I into a K-injective complex in the homotopy category with maps QK ⟶ QI in the derived category, for any abelian category with a derived category. The equivalence is induced by localization up to the canonical quotient comparison (`homotopyHomDerivedCategoryEquiv_apply`) and is natural for precomposition and for maps between K-injective targets (`homotopyHomDerivedCategoryEquiv_naturality`).

For a complex of modules L and a K-injective I, `sheafHomGlobalHomologyEquivDerivedCategoryHom` identifies H⁰Γ(SheafHom(L, I)) additively with Hom_{D(O)}(QL, QI); it is stated for arbitrary universes, assuming `HasSheafify` and `WEqualsLocallyBijective` for abelian-group sheaves. It first reads the class in the homotopy category (Tag 0A8Z) and removes the degree-zero shift, then applies the localization equivalence. `sheafHomSectionHomologyEquivDerivedCategoryHom`, stated for `RingedSite.{u, u, u}`, does the same over an object U for the restrictions, from Tag 0A8Y and the K-injectivity of the restriction of I to the slice.

`homComplexConj` is pre- and postcomposition as a morphism of Hom complexes, and `homComplexConj_v` computes it componentwise; `homologyAddEquiv_conj` shows that on cohomology classes it is precomposition after postcomposition. `globalSectionsComplexMap` is the map of global-section complexes induced by a chain map, and `globalSectionsIso_homMap_v` describes the action of `homMap` on the global sections of the sheaf Hom complex as componentwise pre- and postcomposition.

The module docstring also announces the homotopy-category morphism attached to a local class, the naturality of the local identification, and the local description of `homMap`; these are not in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0A94](https://stacks.math.columbia.edu/tag/0A94) | `sheafHomSectionHomologyEquivDerivedCategoryHom` | sections over an object |
| [0A94](https://stacks.math.columbia.edu/tag/0A94) | `sheafHomGlobalHomologyEquivDerivedCategoryHom` | global sections |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Cohomology/InternalHom/IntoAKInjectiveComplex.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 20 declarations of the source file 11 are kept. The 9 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.RingedSite.homologyAddEquiv_sectionsIso_homMap`, `AlgebraicGeometry.RingedSite.sectionComplexMap`, `AlgebraicGeometry.RingedSite.sectionsIso_homMap`, `AlgebraicGeometry.RingedSite.sheafHomComplexSectionHomologyEquivHomotopyCategory_apply`, `AlgebraicGeometry.RingedSite.sheafHomSectionHomologyEquivDerivedCategoryHom_apply`, `AlgebraicGeometry.RingedSite.sheafHomSectionHomologyEquivDerivedCategoryHom_naturality`, `AlgebraicGeometry.RingedSite.sheafHomSectionHomotopyCategoryHom`, `AlgebraicGeometry.RingedSite.sheafHomSectionHomotopyCategoryHom_eq`, `AlgebraicGeometry.RingedSite.sheafHomSectionHomotopyCategoryHom_naturality`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
