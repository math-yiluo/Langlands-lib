# Quasi-coherent module sheaves under pullback

Module `StacksFrontier.Topology.Sheaves.Modules.Quasicoherent`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Pullback along a morphism f : X → Y of ringed spaces preserves quasi-coherence of sheaves of modules (Tag 01BG).

`AlgebraicGeometry.SheafOfModules.modulePullback_isQuasicoherent` takes a sheaf G of 𝒪_Y-modules with Mathlib's `IsQuasicoherent` instance and gives the same instance for the pullback `(modulePullback f).obj G`. Quasi-coherence is witnessed by a cover of Y by opens V together with a presentation of G|_V as a cokernel of a map of free modules.

The proof chooses such data for G, pulls back the cover to the opens f⁻¹V of X, and transports each presentation with `Stacks.SheafOfModules.pullbackOverPresentation`, proved in an imported file for Tag 01BQ: the inverse image of opens induces a functor from the slice over V to the slice over f⁻¹V, and pullback along it carries presentations to presentations.

The ringed spaces, rings and modules lie in one universe u.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [01BG](https://stacks.math.columbia.edu/tag/01BG) | `modulePullback_isQuasicoherent` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/Modules/Quasicoherent.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
