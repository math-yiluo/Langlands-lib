# Continuous lifts to adic rings

Module `StacksFrontier.RingTheory.FormallySmooth.TopologicalRings.AdicBaseChange`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`exists_continuous_lift_of_isFormallySmooth_of_isAdic` takes a map `f : R →+* S` of linearly topologised rings with `IsFormallySmooth f`, where the topology of `S` is `n`-adic. Let `A` be `I`-adic and `IsAdicComplete I A`, and let `J` be a closed ideal with `J ^ t ≤ I` for some `t ≥ 1`. A continuous `ψ : S →+* A ⧸ J` compatible with a continuous `g : R →+* A` then lifts to a continuous `φ : S →+* A` with `φ.comp f = g` and `Ideal.Quotient.mk J ∘ φ = ψ`. The proof applies `RingHom.FormallySmoothTop.exists_continuous_lift_of_isAdic`.

`isFormallySmooth_iff_formallySmoothNAdic` shows that, for a discrete source `R` and an `n`-adic target `S`, `IsFormallySmooth φ` (the continuous lifting property of Tag 07EB) is equivalent to `RingHom.FormallySmoothNAdic φ n`. In both directions the test ring `A` and `A ⧸ J` carry the discrete topology, which is the `⊥`-adic one, and continuity of a map from `S` amounts to some power `n ^ k` lying in its kernel. For the converse, a lift `g` sends `n ^ k` into `J`, so `n ^ (2k)` maps to zero because `J ^ 2 = ⊥`, and `g` is continuous.

Base change of `RingHom.FormallySmoothNAdic` is `RingHom.FormallySmoothNAdic.baseChange`, available here by import. The module docstring also lists `isFormallySmooth_adic_of_split_baseChange` (Tag 07EH), which this file does not contain.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [07NJ](https://stacks.math.columbia.edu/tag/07NJ) | `exists_continuous_lift_of_isFormallySmooth_of_isAdic` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/FormallySmooth/TopologicalRings/AdicBaseChange.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 10 declarations of the source file 2 are kept. The 8 left out are not needed by the results for which the extract is made: `goodSubring`, `goodSubringRetract`, `isFormallySmooth_adic_of_split_baseChange`, `tensorRetract`, `tensorRetract_includeLeft`, `tensorRetract_includeLeft_mul`, `tensorRetract_map_mem`, `tensorRetract_tmul`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
