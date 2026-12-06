# Regularity in alternative prime-localization models

Module `StacksFrontier.RingTheory.RegularRing.Defs`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let R be a regular ring and p a prime ideal. If an R-algebra S is a localization at p, then S is a regular local ring. `IsRegularRing.isRegularLocalRing_of_isLocalization` transports regular locality from the canonical model along the algebra equivalence of localizations. This is a statement about the prime localization, not a general theorem for localization at an arbitrary submonoid.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [00OD](https://stacks.math.columbia.edu/tag/00OD) | `IsRegularRing.isRegularLocalRing_of_isLocalization` | Definition 00OD is Mathlib's class `IsRegularRing`, which is the source's sentence verbatim (`IsNoetherianRing R` plus `IsRegularLocalRing (Localization.AtPrime p)` for every prime `p`), so no predicate is redefined here. Its defining field pins the concrete model `Localization.AtPrime p`, while the source says "the localizations `R_𝔭`"; this is the definition in that model-independent form, universe-polymorphic in the localization. See the module docstring. |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/RegularRing/Defs.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 2 declarations of the source file 1 are kept. The 1 left out are not needed by the results for which the extract is made: `isRegularRing_of_isLocalization`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
