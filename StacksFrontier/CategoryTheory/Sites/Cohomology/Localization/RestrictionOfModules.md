# Restriction and extension by zero on derived categories

Module `StacksFrontier.CategoryTheory.Sites.Cohomology.Localization.RestrictionOfModules`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Restriction of module sheaves to the slice over U is right adjoint to extension by zero. Exactness of extension by zero implies that degreewise restriction preserves K-injectivity, as stated by `isKInjective_over` for any sheaf of rings `R` on a site, with the objects and morphisms of the site and the sections of `R` in one universe. For a ringed site `X : RingedSite.{u, u, u}` the theorem `restriction_exact` also proves exactness of restriction: it preserves finite limits, and local surjectivity of a map survives restriction, so it preserves epimorphisms.

The definition `derivedExtensionByZeroRestrictionAdjunction` localizes the degreewise adjunction to the unbounded derived categories. The file also identifies sections over U with global sections on the slice at the underived level (`sectionsRestrictionIso`) and names the relevant homotopy and derived functors, such as `derivedRestriction`. These exist by the instance `hasRightDerivedFunctorOfGrothendieck`: every functor out of the homotopy category of a Grothendieck abelian category has an unbounded right derived functor, computed on functorial K-injective resolutions. The derived comparison of sections over U is not in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [08FI](https://stacks.math.columbia.edu/tag/08FI) | `isKInjective_over` |  |
| [08FJ](https://stacks.math.columbia.edu/tag/08FJ) | `derivedExtensionByZeroRestrictionAdjunction` |  |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 4 XVII 4.1.2 | `hasRightDerivedFunctorOfGrothendieck` | partial |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Cohomology/Localization/RestrictionOfModules.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 22 declarations of the source file 21 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.Cohomology.Localization.cohomologyOverObjectIsoRestriction`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
