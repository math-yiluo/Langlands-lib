# Blowups of reduced schemes

Module `StacksFrontier.AlgebraicGeometry.Blowup.Transform.Reduced`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

If the ring of an affine open U is reduced, `isReduced_blowUpAffineChartRing` gives reducedness of the standard chart ring for a section a of I over U. This chart ring is a subring of the localization away from a, so nilpotents vanish. For any ideal sheaf I on a reduced scheme, each of these chart rings is reduced, and `isReduced_blowUp` obtains reducedness of the blowup from its affine chart cover. No finite-generation hypothesis is imposed.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0808](https://stacks.math.columbia.edu/tag/0808) | `isReduced_blowUp` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Blowup/Transform/Reduced.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
