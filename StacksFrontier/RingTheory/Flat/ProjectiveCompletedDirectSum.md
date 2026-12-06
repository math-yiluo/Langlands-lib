# The Mittag-Leffler property of a completed free module

Module `StacksFrontier.RingTheory.Flat.ProjectiveCompletedDirectSum`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `R` be a Noetherian ring, complete for the `I`-adic topology, and `A` any set. `AdicCompletion.isMittagLeffler_finsupp` shows that the `I`-adic completion of the free module `A →₀ R` is a Mittag-Leffler `R`-module (`IsMittagLeffler`), with the test data allowed in universes independent of that of `A`. The comparison map from the completed direct sum to the product `A → R` is universally injective; the product is flat and Mittag-Leffler, by private versions of these facts proved here in the needed universe generality; and the Mittag-Leffler property passes from the target of a universally injective map to its source. The argument lifts everything to a single universe and shrinks the resulting finite witness back.

Flatness of the same completion is the library's `AdicCompletion.flat_directSum`, declared in another file and listed in the table below.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [05DJ](https://stacks.math.columbia.edu/tag/05DJ) | `AdicCompletion.isMittagLeffler_finsupp` | the Mittag-Leffler property; the direct sum `⊕_{α ∈ A} R` is spelled `A →₀ R`. Mittag-Leffler is `IsMittagLeffler`, condition (1) of 059E, as in 059N and 059X. |
| [05DJ](https://stacks.math.columbia.edu/tag/05DJ) | `AdicCompletion.flat_directSum` | flatness; neither `IsAdicComplete` nor the shape of the direct sum is needed, so the library statement is the more general Tag 06LE |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Flat/ProjectiveCompletedDirectSum.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
