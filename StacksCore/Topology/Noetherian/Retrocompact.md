# Retrocompactness in a Noetherian space

Module `StacksCore.Topology.Noetherian.Retrocompact`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a Noetherian topological space `X` and any subset `E ⊆ X`, `noetherianSpace_isRetrocompact` states that `E` is retrocompact: its intersection with any quasi-compact open of `X` is quasi-compact. The proof uses that every subset of a Noetherian space is quasi-compact.

The module docstring also names Mathlib's `TopologicalSpace.NoetherianSpace.compactSpace` (a Noetherian space is quasi-compact) as Tag 04ZA, part (1); the file carries no attribute for it.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [04ZA](https://stacks.math.columbia.edu/tag/04ZA) | `noetherianSpace_isRetrocompact` | part (2) |
| [04ZA](https://stacks.math.columbia.edu/tag/04ZA) | `TopologicalSpace.NoetherianSpace.compactSpace` | (1) |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | 0 2.2.4 | `TopologicalSpace.NoetherianSpace.compactSpace` | first assertion |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksCore/Topology/Noetherian/Retrocompact.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
