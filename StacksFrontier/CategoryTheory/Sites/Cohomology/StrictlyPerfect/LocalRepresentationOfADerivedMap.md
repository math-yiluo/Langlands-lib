# Representing a derived morphism locally by cochain maps

Module `StacksFrontier.CategoryTheory.Sites.Cohomology.StrictlyPerfect.LocalRepresentationOfADerivedMap`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Assume that every slice topology of the ringed site admits sheafification of abelian groups with `WEqualsLocallyBijective`, and that O|_U-modules have a derived category. If E is strictly perfect on the slice over U, every morphism α from its class to the class of a complex F in the derived category is represented, along every arrow f : V ⟶ U of some covering sieve, by a map β of the complexes restricted by `SheafOfModules.overMap`: the image of α under the derived restriction functor equals Q(β) up to the comparison `mapDerivedCategoryFactors`. The theorem `exists_coveringSieve_complexMap_independentUniverses` allows the objects and the morphisms of the site to lie in independent universes; `exists_coveringSieve_complexMap` is the statement when they lie in the same universe, and is deduced from it.

A left fraction represents the original morphism by a map E→W followed by the inverse of a quasi-isomorphism F→W. Local lifting up to homotopy through that quasi-isomorphism gives the required cochain map. No global cochain representative is asserted.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [08FR](https://stacks.math.columbia.edu/tag/08FR) | `exists_coveringSieve_complexMap` | local_representation |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Cohomology/StrictlyPerfect/LocalRepresentationOfADerivedMap.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 4 declarations of the source file 3 are kept. The 1 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.RingedSite.exists_lower_bound`.
- 1 command that is not a declaration is left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
