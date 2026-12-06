# Resolution by normalized blowups

Module `StacksFrontier.AlgebraicGeometry.ResolutionOfSurfaces.Resolution.NormalizedBlowUps`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

The predicate `HasResolutionByNormalizedBlowUps` asks for the finiteness of irreducible components on compact opens needed to form the normalization of the base, and for a chain from that normalization through finitely many normalized blowups at closed points whose endpoint is regular (`StacksIsRegular`). The chain is the inductive predicate `NormalizedBlowUpChain`, whose two constructors, `NormalizedBlowUpChain.normalization` and `NormalizedBlowUpChain.blowUp`, require each stage to be proper over the base. This file gives the definitions; it does not establish existence for any class of surfaces.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0BGL](https://stacks.math.columbia.edu/tag/0BGL) | `HasResolutionByNormalizedBlowUps` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ResolutionOfSurfaces/Resolution/NormalizedBlowUps.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
