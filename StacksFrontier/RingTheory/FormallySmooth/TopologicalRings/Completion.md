# Formal smoothness and adic completion

Module `StacksFrontier.RingTheory.FormallySmooth.TopologicalRings.Completion`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

A continuous homomorphism between adic rings is formally smooth exactly when the corresponding homomorphism into the completed target, or the induced map of completions, is formally smooth.

`isFormallySmooth_iff_adicCompletion` takes ideals `m` of `R` and `n` of `S` with `hm : m.FG` and `hn : n.FG`, and `f : R →+* S` continuous for the `m`-adic and `n`-adic topologies. Each completion is the uniform completion `Completion R` or `Completion S` for the adic structure installed by `WithIdeal`, given the adic topology of the extended ideal; since `m` and `n` are finitely generated, these are the `m`-adic and `n`-adic topologies of the completions (Tag 05GG). The theorem states `IsFormallySmooth f ↔ IsFormallySmooth toShat` and `IsFormallySmooth toShat ↔ IsFormallySmooth fhat`, where `toShat` is `Completion.coeRingHom.comp f` and `fhat` is `Completion.mapRingHom f hf`.

Public auxiliary results:

- `Stacks.FormallySmooth.TopologicalRings.continuous_ringHom_to_discrete_iff`: a map from an `I`-adic ring to a discrete ring is continuous if and only if its kernel contains a power of `I`.
- `Stacks.FormallySmooth.TopologicalRings.continuous_ringHom_adic_iff`: a map is continuous for the `I`-adic and `J`-adic topologies if and only if every `(J ^ n).comap f` contains a power of `I`.
- `continuous_coeRingHom_adic` and `continuous_mapRingHom_adic`: the canonical map to the completion and the induced map of completions are continuous for the extended ideal topologies.
- `isLocalHom_mapRingHom`: for a continuous local homomorphism of local rings whose maximal ideals are finitely generated, the induced map of completions at the maximal ideals is local.

The proof extends continuous maps into discrete test rings and their quotients across completion to compare square-zero lifting problems. Two such maps out of a completion agree if they agree on the original ring, because each element of the completion is congruent to an element of the original ring modulo every power of the extended ideal; finite generation identifies the kernels of the quotient evaluations with these powers.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [07ED](https://stacks.math.columbia.edu/tag/07ED) | `isFormallySmooth_iff_adicCompletion` |  |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | 0 19.3.6 | `isFormallySmooth_iff_adicCompletion` | adic top., f.g. ideals |
| EGA | 0 19.9.4 | `isFormallySmooth_iff_adicCompletion` | a) <=> b) <=> c) |
| EGA | IV 17.5.3 | `isFormallySmooth_iff_adicCompletion` | d) ⇔ d') |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/FormallySmooth/TopologicalRings/Completion.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 16 declarations of the source file 13 are kept. The 3 left out are not needed by the results for which the extract is made: `uniformAdicCompletionMap`, `uniformAdicCompletionMap_comp_algebraMap`, `uniformCompletionRingEquiv_comp_mapRingHom`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 3 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
