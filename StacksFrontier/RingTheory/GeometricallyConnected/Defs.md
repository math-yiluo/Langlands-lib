# Geometrically connected algebras

Module `StacksFrontier.RingTheory.GeometricallyConnected.Defs`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`Algebra.IsGeometricallyConnected k S` (a class): for a field `k` and a `k`-algebra `S`, the spectrum `PrimeSpectrum (K ⊗[k] S)` is a connected space for every field extension `K/k` in the universe of `k`; this is the field `connectedSpace_primeSpectrum_tensorProduct`. A connected space is nonempty, so the zero algebra is not geometrically connected.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [037T](https://stacks.math.columbia.edu/tag/037T) | `IsGeometricallyConnected` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/GeometricallyConnected/Defs.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
