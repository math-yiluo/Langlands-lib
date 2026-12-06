# Catenarity from an open covering

Module `StacksFrontier.Topology.Noetherian.CatenaryOpenCovering`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

The file proves that a topological space covered by open catenary subspaces is catenary. Catenarity is `IrreducibleClosedsCodim.IsCatenarySpace` of `StacksFrontier.Topology.Dimension.Catenary` (Tag 02I1): for every pair of irreducible closed subsets T ≤ T′, the codimension `topCodim T T'` is finite and equals the length of every maximal chain from T to T′.

In `CatenaryTopologicalSpace`, `closureInAmbient U Z` sends an irreducible closed subset Z of a subspace U to the closure of Z in X, and, for U open, `restrictToOpen U hU T hT` sends an irreducible closed subset T of X that meets U to its preimage T ∩ U in U; `coe_closureInAmbient` and `coe_restrictToOpen` give the carriers. For U open:

- `closureInAmbient_restrictToOpen` and `restrictToOpen_closureInAmbient`: the two maps are inverse, since a nonempty open part of an irreducible set is dense in it; `closureInAmbient_meets_open` says that the closure meets U.
- `closureInAmbient_strictMono`: `closureInAmbient U` is strictly monotone; `meets_open_of_ge` says that every irreducible closed set containing one that meets U meets U.
- `topCodim_eq_of_open`: if T and T′ meet U, the codimension of T ∩ U in T′ ∩ U computed in U equals `topCodim T T'`; chains are carried in both directions with the same lengths.
- `map_restrictToOpen_maximal`: if T ≤ T′ and T meets U, every maximal chain from T to T′ restricts to a maximal chain of U, of the same length, between the restrictions.

## Main results

- `HasOpenCoveringByCatenarySpaces X` asks for a family of open subsets covering X, each catenary in the subspace topology. Its index type lies in an arbitrary universe.
- `isCatenary_of_hasOpenCoveringByCatenarySpaces`: such a space is catenary. For T ≤ T′, a member U of the covering that meets T meets every irreducible closed set above T, and the question is transported to U by the two results above.
- `isCatenary_of_homeomorph`: catenarity is carried along a homeomorphism, which induces an order isomorphism of irreducible closed subsets.

## Watch for

The module docstring announces both statements of Tag 02I2, the converse (a catenary space has such a covering) and catenarity of locally closed subspaces of a catenary space, together with the open and closed cases; the file holds only the direction from a covering to catenarity.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | 0 2.1.6 | `closureInAmbient` |  |
| EGA | III 4.4.4 | `closureInAmbient` | partial |
| EGA | 0 2.1.6 | `restrictToOpen` |  |
| EGA | 0 2.1.6 | `closureInAmbient_restrictToOpen` | density of Z ∩ U in Z |
| SGA | 3 VIB 4.2 | `closureInAmbient_restrictToOpen` | partial |
| EGA | 0 2.1.6 | `restrictToOpen_closureInAmbient` |  |
| EGA | 0 14.2.3 | `topCodim_eq_of_open` | special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Noetherian/CatenaryOpenCovering.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 30 declarations of the source file 21 are kept. The 9 left out are not needed by the results for which the extract is made: `CatenaryTopologicalSpace.hasOpenCoveringByCatenarySpaces_of_isCatenary`, `CatenaryTopologicalSpace.isCatenary_iff_hasOpenCoveringByCatenarySpaces`, `CatenaryTopologicalSpace.isCatenary_of_isClosed`, `CatenaryTopologicalSpace.isCatenary_of_isLocallyClosed`, `CatenaryTopologicalSpace.isCatenary_of_isOpen`, `CatenaryTopologicalSpace.isCatenary_univ_of_isCatenary`, `CatenaryTopologicalSpace.map_closureInAmbient_maximal`, `CatenaryTopologicalSpace.restrictToOpen_carrier`, `CatenaryTopologicalSpace.subtypeClosureHomeomorph`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 7 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
