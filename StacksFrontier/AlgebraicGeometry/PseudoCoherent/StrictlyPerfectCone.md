# Local lifts up to homotopy from strictly perfect complexes

Module `StacksFrontier.AlgebraicGeometry.PseudoCoherent.StrictlyPerfectCone`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let α : E → F and f : G → F be maps of complexes of module sheaves. Suppose E is strictly perfect with zero terms below a, and f induces isomorphisms on cohomology above a and an epimorphism at a. Then `exists_local_lift_homotopy` proves that around each point α factors through f up to chain homotopy after restriction to an open (Tag 08C8).

Restriction to the open is the slice functor `SheafOfModules.overFunctor`. The long exact sequence of the mapping-cone triangle shows that the cone of f has no cohomology in degrees at least a (`isZero_homology_mappingCone`). The composite of α with the cone inclusion is therefore locally null-homotopic by Tag 08C7. Exactness of maps into the restricted cone triangle in the homotopy category gives the lift, and choosing a chain-map representative gives the stated local homotopy.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [08C8](https://stacks.math.columbia.edu/tag/08C8) | `exists_local_lift_homotopy` |  |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 6 I 4.2 | `exists_local_lift_homotopy` | ringed space case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/PseudoCoherent/StrictlyPerfectCone.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
