# Detecting geometrically connected fibres by étale neighbourhoods

Module `StacksFrontier.AlgebraicGeometry.Morphisms.EtaleNeighbourhood.GeometricallyConnectedFibre`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For `f : X ⟶ S` and `s ∈ S`, `AlgebraicGeometry.geometricallyConnected_fiber_iff_forall_etaleNeighborhood` says that `X_s/κ(s)` is geometrically connected exactly when, for every pointed étale neighbourhood `(U, u) → (S, s)`, the fibre of `X ×_S U ⟶ U` at u is connected.

That fibre is the base change of `X_s` to `κ(u)`, giving necessity. Conversely every finite separable extension of `κ(s)` occurs, up to isomorphism over `κ(s)`, as such a residue field. Connectedness over all those extensions detects geometric connectedness. No properness or finite-type hypothesis is placed on f.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [03GZ](https://stacks.math.columbia.edu/tag/03GZ) | `geometricallyConnected_fiber_iff_forall_etaleNeighborhood` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Morphisms/EtaleNeighbourhood/GeometricallyConnectedFibre.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
