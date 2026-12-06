# Local connectedness of locally Noetherian spaces

Module `StacksFrontier.Topology.Noetherian.LocallyConnected`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

A Noetherian open neighbourhood at each point suffices to construct a basis of connected open neighbourhoods.

`TopologicalSpace.IsLocallyNoetherianSpace.locallyConnectedSpace` gives Mathlib's `LocallyConnectedSpace` from the library's predicate `IsLocallyNoetherianSpace`, passed as an explicit hypothesis. The helper `NoetherianSpace.stacks_finite_connectedComponents` shows that a Noetherian space has finitely many connected components, by a surjection from the finitely many irreducible components. When the connected components are finite in number, `isClopen_connectedComponent_of_finite_connectedComponents` proves each clopen because its complement is a finite union of closed components; this avoids Mathlib's clopenness result, which assumes local connectedness.

Given an open neighbourhood U of a point x and an open neighbourhood W of x that is Noetherian as a subspace, `exists_isConnected_isOpen_subset_of_noetherian` takes the connected component of x in W ∩ U. That subspace is Noetherian, so the component is clopen in it and gives a connected open neighbourhood of x in the ambient space contained in U.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [04MF](https://stacks.math.columbia.edu/tag/04MF) | `IsLocallyNoetherianSpace.locallyConnectedSpace` |  |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | I 6.1.9 | `exists_isConnected_isOpen_subset_of_noetherian` | partial |
| EGA | I 6.1.9 | `IsLocallyNoetherianSpace.locallyConnectedSpace` |  |
| SGA | 3 X 7.0 | `IsLocallyNoetherianSpace.locallyConnectedSpace` | local connectedness |
| SGA | 4 VI 2.18 | `IsLocallyNoetherianSpace.locallyConnectedSpace` | special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Noetherian/LocallyConnected.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- Renamed, the source's name being declared elsewhere as well (`licenses/Stacks/STX-RENAMES.tsv.md`): `TopologicalSpace.NoetherianSpace.finite_connectedComponents` is `TopologicalSpace.NoetherianSpace.stacks_finite_connectedComponents` here.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 4 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
