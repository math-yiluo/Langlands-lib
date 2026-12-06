# Quasi-regularity on a neighbourhood of a prime

Module `StacksFrontier.RingTheory.Sequence.QuasiRegular.Basic.SpreadToStandardOpen`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Quasi-regularity of a list on a finite module can spread from localization at a prime to a single standard open containing that prime.

`RingTheory.Sequence.exists_notMem_isQuasiRegular_away_of_isQuasiRegular_atPrime` takes a Noetherian commutative ring R, a finite R-module M, and a prime ideal p. If the image of the list in R localized at p is quasi-regular on the localized module, there is a g outside p such that the image of the list in R with g inverted is quasi-regular on the corresponding localization of M. The construction is `Stacks.QuasiregularSequence.BasicOpenSpread.solution`.

The comparison maps for localization yield a kernel criterion. Since the canonical map is always surjective, the localized list is quasi-regular precisely when each kernel element of the original map is killed by some allowed denominator. The source is finite over the polynomial ring on the list variables over R/J, where J is the list ideal. This polynomial ring is Noetherian, so the kernel is finitely generated over it. The product of denominators killing the generators lies outside p and kills the entire kernel.

The ring and module localizations are specified abstractly through `IsLocalization.AtPrime`, `IsLocalization.Away`, and `IsLocalizedModule`, with compatible module actions. The same g works for every choice of model for the localization away from g. The Noetherian and module-finiteness assumptions furnish a single denominator for the whole kernel.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [061Q](https://stacks.math.columbia.edu/tag/061Q) | `exists_notMem_isQuasiRegular_away_of_isQuasiRegular_atPrime` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Sequence/QuasiRegular/Basic/SpreadToStandardOpen.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
