# Relative pseudo-coherence on every compatible affine pair

Module `StacksFrontier.AlgebraicGeometry.PseudoCoherent.AffinePairLocality`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For f : X → S locally of finite type and a derived module sheaf E, `isPseudoCoherentFrom_iff_forall_affinePair` says that relative m-pseudo-coherence is equivalent to the affine-pair condition on every compatible pair of affine opens U⊆f⁻¹(V) (Tag 09UJ).

The statement is phrased as `AffinePairComparison f E m`, and its proof only pairs two imported implications: the forward one, `isPseudoCoherentFromOnAffinePair_of_isPseudoCoherentFrom`, is the locality comparison on affine pairs, using restriction on the source and changes of affine base; the reverse one, `isPseudoCoherentFrom_of_forall_affinePair`, uses all affine pairs to choose the covers required in the definition. The pair condition tests pseudo-coherence of a derived pushforward along a suitable closed immersion into affine space over V.

The module docstring also announces that relative m-pseudo-coherence survives restriction to compatible open subschemes, that the pair condition holds at every closed immersion, and the moves used in the proof; these are not in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [09UJ](https://stacks.math.columbia.edu/tag/09UJ) | `isPseudoCoherentFrom_iff_forall_affinePair` | affine-open characterization |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/PseudoCoherent/AffinePairLocality.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 20 declarations of the source file 1 are kept. The 19 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- The one reference to EGA or SGA that the source writes as an attribute of that library belongs to a declaration left out.
