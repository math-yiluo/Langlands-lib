# Definition of a G-ring

Module `StacksFrontier.RingTheory.GRing.Defs`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`StacksIsGRing R`: a commutative ring `R` is a G-ring if it is Noetherian and, for every prime `p`, the canonical map from `R_p` to its completion at the maximal ideal is regular (`IsRegularRingHom`).

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [07GH](https://stacks.math.columbia.edu/tag/07GH) | `StacksIsGRing` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/GRing/Defs.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- Renamed, the source's name being declared elsewhere as well (`licenses/Stacks/STX-RENAMES.tsv.md`): `IsGRing` is `StacksIsGRing` here.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
