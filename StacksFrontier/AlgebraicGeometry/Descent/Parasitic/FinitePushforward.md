# Finite pushforward and finite presentation

Module `StacksFrontier.AlgebraicGeometry.Descent.Parasitic.FinitePushforward`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a finite map π : X → Y over S with X and Y locally of finite type over S and a quasi-coherent M on X, `isFinitelyPresentedRelative_modulePushforward_iff` compares relative finite presentation of M with that of π_*M. It identifies pushforward along the underlying ringed-space map with scheme pushforward. If f : X → Y itself is finite and finitely presented, `isFinitePresentation_iff_pushforward_isFinitePresentation` takes S = Y and the identity on the target; the relative-to-absolute comparisons give the equivalence for absolute finite presentation. Quasi-coherence is used for those comparisons.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [05B4](https://stacks.math.columbia.edu/tag/05B4) | `isFinitePresentation_iff_pushforward_isFinitePresentation` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Descent/Parasitic/FinitePushforward.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
