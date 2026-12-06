# Local generation of modules under pullback

Module `StacksFrontier.Topology.Sheaves.Modules.Generators.LocallyGeneratedPullback`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a morphism f : X → Y of ringed spaces, pullback preserves local generation of a sheaf of modules by sections (Tag 01B3).

`Stacks.SheafOfModules.modulePullback_nonempty_localGeneratorsData` assumes `hG : Nonempty G.LocalGeneratorsData` for a sheaf of 𝒪_Y-modules G: an open cover of Y and, on each member V, a family of sections generating G|_V. The conclusion is such data for the pullback `(modulePullback f).obj G`, with index types in universe u; the data for G is first shrunk to that universe.

The proof pulls back the cover. On each preimage f⁻¹V it moves the given generators from the slice over V to sheaves on V, pulls them back along the restriction f⁻¹V → V of f, which preserves generating families, and returns to the slice over f⁻¹V through `modulePullbackOpenPreimageIso` (pullback commutes with restriction to f⁻¹V) and the equivalence between sheaves on an open and sheaves on its slice.

The ringed spaces, rings and modules lie in one universe u.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [01B3](https://stacks.math.columbia.edu/tag/01B3) | `modulePullback_nonempty_localGeneratorsData` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/Modules/Generators/LocallyGeneratedPullback.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
