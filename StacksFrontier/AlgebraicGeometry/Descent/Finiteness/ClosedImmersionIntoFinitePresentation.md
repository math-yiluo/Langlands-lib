# Factoring through a closed immersion over a finitely presented scheme

Module `StacksFrontier.AlgebraicGeometry.Descent.Finiteness.ClosedImmersionIntoFinitePresentation`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let f : X → S be locally of finite type, with X quasi-compact and quasi-separated and S quasi-separated. The theorem `exists_finitePresentation_closedImmersion` factors f as a closed immersion X → X′ followed by a finitely presented morphism X′ → S. Start with a factorization as an immersion into a finitely presented Y over S, closed inside an open of Y. The image of X is compact, so `exists_finite_affineOpens_cover_of_isCompact` gives finitely many affine opens of Y covering the image within that open. Their union is the needed quasi-compact open X′; the immersion stays closed there.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [01ZG](https://stacks.math.columbia.edu/tag/01ZG) | `exists_finitePresentation_closedImmersion` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Descent/Finiteness/ClosedImmersionIntoFinitePresentation.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
