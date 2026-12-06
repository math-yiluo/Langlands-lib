# Perfect complexes and perfect derived objects

Module `StacksFrontier.CategoryTheory.Sites.Cohomology.Perfect.PerfectObjects`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`IsPerfectComplex` means that each object of the ringed site admits a covering family on whose slices the restriction of the complex receives a quasi-isomorphism from a strictly perfect complex. `exists_coversTop_isStrictlyPerfect_of_isPerfectComplex` collects the source objects from these covers into one family covering the site in the sense of `CoversTop`, with the same model property on each member. This uses the covering sieve at each object to show that arrows factoring through a family member cover there.

`IsPerfect` asks a derived object to be isomorphic to the derived class of a perfect complex. The local representatives are strictly perfect; the definition does not require a globally strictly perfect representative.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [08G5](https://stacks.math.columbia.edu/tag/08G5) | `IsPerfectComplex` | perfect complexes |
| [08G5](https://stacks.math.columbia.edu/tag/08G5) | `IsPerfect` | perfect derived-category objects |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Cohomology/Perfect/PerfectObjects.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
