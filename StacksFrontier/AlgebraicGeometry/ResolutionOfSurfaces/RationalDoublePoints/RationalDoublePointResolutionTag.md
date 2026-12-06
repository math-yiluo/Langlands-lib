# Resolution of a rational double point by singular point blowups

Module `StacksFrontier.AlgebraicGeometry.ResolutionOfSurfaces.RationalDoublePoints.RationalDoublePointResolutionTag`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let A be a two-dimensional normal Nagata local domain defining a rational singularity, with normal domain completion, and suppose A is Gorenstein. By `exists_singularPointBlowupChain_isRegular_of_definesRationalSingularity`, there is a finite sequence of blowups at singular closed points starting at Spec A and ending in a regular scheme. Every stage is normal with a finite singular locus, and the stalks at those singular points are rings of rational double point situations.

The theorem supplies the concrete four levels and their descent proofs to the abstract termination result. A second statement, `exists_singularPointBlowupChain_isNormal_isRegular`, for Noetherian A, records only the normality of the intermediate stages and regularity at the end.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0BGE](https://stacks.math.columbia.edu/tag/0BGE) | `exists_singularPointBlowupChain_isRegular_of_definesRationalSingularity` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ResolutionOfSurfaces/RationalDoublePoints/RationalDoublePointResolutionTag.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
