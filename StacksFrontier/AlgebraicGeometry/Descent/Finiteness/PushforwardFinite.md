# Finite type detected by finite pushforward

Module `StacksFrontier.AlgebraicGeometry.Descent.Finiteness.PushforwardFinite`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a finite morphism f : X → Y and quasi-coherent F on X, `isFiniteType_iff_pushforward_isFiniteType` identifies finite type of F with finite type of f_*F. The reverse direction is `isFiniteType_of_pushforward_isFiniteType`: the preimage of each affine open V of Y is affine, and the sections of F on it are finite over Γ(Y,V) by the direct-image hypothesis. They are therefore finite over the ring of the affine preimage; the affine cover detects finite type. The other direction is finite type of direct image along a finite morphism, `PushforwardCoherent.isFiniteType_pushforward_of_isFinite`.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [05B3](https://stacks.math.columbia.edu/tag/05B3) | `isFiniteType_iff_pushforward_isFiniteType` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Descent/Finiteness/PushforwardFinite.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
