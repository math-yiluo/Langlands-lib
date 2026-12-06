# Detecting properness of a modification at a closed point

Module `StacksFrontier.AlgebraicGeometry.Morphisms.ModificationProperties`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let s be a closed point with quasi-compact punctured-open inclusion. For a finitely presented object over the base that is identified with the base away from s, properness of its structural morphism is equivalent to properness after base change to the spectrum of the local ring at s (`isProper_iff_isProper_baseChange`). One direction is stability under base change. For the other, use properness away from s and spread the properness of the local model to an open containing s and the punctured open, hence to the whole base. The equivalence of categories and the separated, finite and étale cases that the module docstring announces are not in this file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0BFN](https://stacks.math.columbia.edu/tag/0BFN) | `isProper_iff_isProper_baseChange` | proper |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Morphisms/ModificationProperties.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 10 declarations of the source file 7 are kept. The 3 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.GlueingNearPoint.etale_iff_etale_baseChange`, `AlgebraicGeometry.GlueingNearPoint.isFinite_iff_isFinite_baseChange`, `AlgebraicGeometry.GlueingNearPoint.isSeparated_iff_isSeparated_baseChange`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
