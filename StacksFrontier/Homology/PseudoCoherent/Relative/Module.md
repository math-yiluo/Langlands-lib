# Relative pseudo-coherence of modules and free resolutions

Module `StacksFrontier.Homology.PseudoCoherent.Relative.Module`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let A be a finite-type algebra over a commutative ring R and M an A-module, all in one universe. `moduleRelativelyPseudoCoherent_iff_finiteness_and_resolutions` gives four equivalences: relative 0-pseudo-coherence of M is finite generation over A; relative (−1)-pseudo-coherence is `Module.FinitePresentationRel R A M`; for d natural, relative (−d)-pseudo-coherence means that for every surjection R[x₁, …, xₙ] → A, M with scalars restricted along it satisfies `HasFiniteFreeResolutionOfLength` through d; and relative pseudo-coherence means that every such restriction has a resolution by finite free modules (`FiniteFreeModuleResolution`).

Restriction of scalars commutes with placing M in degree zero, so the proof applies the absolute module criterion over each polynomial ring. Surjectivity of the presentation identifies finite generation over the polynomial ring with finite generation over A, and the criterion for relative finite presentation by all presentations handles degree −1.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0675](https://stacks.math.columbia.edu/tag/0675) | `moduleRelativelyPseudoCoherent_iff_finiteness_and_resolutions` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Homology/PseudoCoherent/Relative/Module.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
