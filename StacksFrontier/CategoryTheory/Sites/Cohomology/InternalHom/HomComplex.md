# Internal Hom complexes and their sections on a ringed site

Module `StacksFrontier.CategoryTheory.Sites.Cohomology.InternalHom.HomComplex`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For sheaves of `O`-modules A, B on a ringed site, `internalHomSheaf` has as sections over U the module maps A|_U ⟶ B|_U over the slice site, with scalar action and restriction. `internalHomPre` and `internalHomPost` give the two actions on maps; the Hom sheaf into a zero object is zero (`internalHomSheaf_isZero_of_isZero_target`).

`sheafHomComplex` (Tag 0A8X) is the internal Hom of integer-indexed cochain complexes L, M. The degree-n term is the product over p + n = q of the internal Hom sheaves from Lᵖ to M^q, and the differential is postcomposition with d_M minus (−1)ⁿ times precomposition with d_L. The square-zero relation uses the two square-zero differentials and commutation of pre- and postcomposition.

The structure `SheafHomComplex` records a complex of `O`-modules together with an isomorphism of its section complex over each U with the ordinary Hom complex of the restricted complexes, compatible with restriction and with the `O(U)`-action, and an isomorphism of its global sections complex with the Hom complex `L.HomComplex M` lifted along `AddCommGrpCat.uliftFunctor`. For `sheafHomComplex`, the local isomorphism uses that evaluation commutes with the products in the terms, with the differential checked on projections. `abelianGlobalSectionsFunctor` forms the group of compatible global families; the global isomorphism identifies it with a limit, and its cochain formula is `sheafHomComplex_globalSectionsIso_v_app`.

`sheafHomComplexHomologyEquivHomotopyCategory` (Tag 0A8Z) identifies Hⁿ of the global sections with homotopy-category maps L ⟶ M[n], for arbitrary universes. `sheafHomComplexSectionHomologyEquivHomotopyCategory` (Tag 0A8Y) identifies Hⁿ of the sections over U with homotopy-category maps L|_U ⟶ M|_U[n]; it is stated only for `RingedSite.{u, u, u}` with modules in universe u. Both are the cohomology of the Hom complex read as homotopy classes; they need no K-injectivity and compare to the homotopy category, not to the derived category.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0A8X](https://stacks.math.columbia.edu/tag/0A8X) | `sheafHomComplex` |  |
| [0A8Z](https://stacks.math.columbia.edu/tag/0A8Z) | `sheafHomComplexHomologyEquivHomotopyCategory` |  |
| [0A8Y](https://stacks.math.columbia.edu/tag/0A8Y) | `sheafHomComplexSectionHomologyEquivHomotopyCategory` |  |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 4½ Arcata 1.6.5 | `abelianGlobalSectionsFunctor` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Cohomology/InternalHom/HomComplex.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 71 declarations of the source file 66 are kept. The 5 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.RingedSite.instAdditiveSheafCJAddCommGrpCatCompFunctorOppositeSheafToPresheafObjEvaluationOp`, `AlgebraicGeometry.RingedSite.instPreservesZeroMorphismsSheafOfModulesCRingSheafOOverOverRingCatOverFunctor`, `AlgebraicGeometry.RingedSite.sheafHomComplex_globalSectionsIso`, `AlgebraicGeometry.RingedSite.sheafHomComplex_obj`, `AlgebraicGeometry.RingedSite.sheafHomComplex_sectionsIso`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
