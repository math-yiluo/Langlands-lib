# Quasi-coherence on a covering family of slices

Module `StacksFrontier.AlgebraicGeometry.Topologies.QuasicoherentLocality`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`isQuasicoherentOnSite_iff_coversTop_hasGlobalPresentation` characterizes quasi-coherence by a family of objects satisfying `CoversTop`, on whose slices the module has a global presentation. For an arbitrary object, arrows whose sources map to some member of that family form a covering sieve; transport of presentations along those slice maps proves quasi-coherence. Conversely the objects carrying presentations form a covering family by the local definition.

`isQuasicoherentOnSite_of_coversTop_hasGlobalPresentation` is the sufficient direction; its primed form allows a family indexed in an arbitrary universe. Ring and module universes can differ.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [03DN](https://stacks.math.columbia.edu/tag/03DN) | `isQuasicoherentOnSite_iff_coversTop_hasGlobalPresentation` | quasi_coherent |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Topologies/QuasicoherentLocality.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
