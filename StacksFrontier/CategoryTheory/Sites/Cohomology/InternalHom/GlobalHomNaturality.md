# Naturality of global Hom cohomology into K-injectives

Module `StacksFrontier.CategoryTheory.Sites.Cohomology.InternalHom.GlobalHomNaturality`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let X be a ringed site with all three universes equal (`RingedSite.{u, u, u}`), modules in `SheafOfModules.{u}`, and the standard derived category. For complexes L, I of `O`-modules, `sheafHomGlobalHomotopyCategoryHom` reads a class in H⁰Γ(SheafHom(L, I)) as a morphism L ⟶ I in the homotopy category, through the ordinary Hom complex. `uliftHomologyIso` compares the homology of a degreewise universe lift with the lift of the homology; `ulift_mapHomologyIso_naturality` and `globalSectionsIso_homMap` show that this comparison and the global description of SheafHom are compatible with morphisms.

For k : L' ⟶ L and m : I ⟶ I', `sheafHomGlobalHomotopyCategoryHom_naturality` identifies the class of `homMap k m` applied to η with composition by k and m in the homotopy category; no K-injectivity is needed there. When I and I' are K-injective, passing to the derived category gives `sheafHomGlobalHomologyEquivDerivedCategoryHom_naturality`: the map induced by `homMap k m` on H⁰ becomes precomposition with `Q.map k` and postcomposition with `Q.map m` in D(O). The proof combines the two stages of naturality, using that localization gives the Hom equivalence into K-injective targets (`sheafHomGlobalHomologyEquivDerivedCategoryHom_apply`).

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0A94](https://stacks.math.columbia.edu/tag/0A94) | `sheafHomGlobalHomologyEquivDerivedCategoryHom_naturality` | global sections, naturality |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Cohomology/InternalHom/GlobalHomNaturality.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 10 declarations of the source file 9 are kept. The 1 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.RingedSite.sheafHomComplexHomologyEquivHomotopyCategory_apply`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
