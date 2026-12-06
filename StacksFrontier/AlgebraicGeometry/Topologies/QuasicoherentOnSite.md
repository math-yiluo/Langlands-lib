# Quasi-coherence by local presentations on a ringed site

Module `StacksFrontier.AlgebraicGeometry.Topologies.QuasicoherentOnSite`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`uliftForPresentation` raises the universe of module sections without changing the coefficient sheaf of rings. `HasGlobalPresentation` asks that the lifted module be a cokernel of a map between coproducts of copies of the lifted rank-one unit, with all three universal properties in the presentation universe.

`IsQuasicoherentOnSite` requires each object to have a covering family such that the module restricted to each member's slice has a global presentation. `isQuasicoherentOnSite` is the corresponding object property. This definition does not require the ring and module section universes to agree or assume sheafification on slices.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [03DL](https://stacks.math.columbia.edu/tag/03DL) | `IsQuasicoherentOnSite` | quasi_coherent |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Topologies/QuasicoherentOnSite.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 7 declarations of the source file 6 are kept. The 1 left out are not needed by the results for which the extract is made: `SheafOfModules.instIsQuasicoherentOnSiteFullSubcategoryObj`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
