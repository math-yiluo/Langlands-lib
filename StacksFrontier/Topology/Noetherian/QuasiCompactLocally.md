# Quasi-compact locally Noetherian spaces

Module `StacksFrontier.Topology.Noetherian.QuasiCompactLocally`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

A quasi-compact space with Noetherian open neighbourhoods is Noetherian.

`noetherianSpace_of_isLocallyNoetherianSpace` proves `NoetherianSpace X` from `CompactSpace X` and the library’s `IsLocallyNoetherianSpace X`. It takes a finite subcover from the cover by Noetherian open neighbourhoods. Every open set is a finite union of its intersections with the members of that subcover. Each intersection is compact by Noetherianity of the corresponding subspace, so every open set is compact.

Here `CompactSpace` expresses quasi-compactness and allows non-Hausdorff spaces. The result is Tag 04ZB.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [04ZB](https://stacks.math.columbia.edu/tag/04ZB) | `noetherianSpace_of_isLocallyNoetherianSpace` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Noetherian/QuasiCompactLocally.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
