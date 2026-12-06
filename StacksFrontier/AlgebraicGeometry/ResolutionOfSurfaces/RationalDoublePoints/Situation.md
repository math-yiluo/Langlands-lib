# The rational double point situation

Module `StacksFrontier.AlgebraicGeometry.ResolutionOfSurfaces.RationalDoublePoints.Situation`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`RationalDoublePointSituation` packages Tag 0BGC: a two-dimensional local normal Nagata domain that defines a rational singularity, has normal maximal-ideal-adic completion, is Gorenstein, and is not regular. Noetherianness is obtained from the Nagata hypothesis. The spectrum and its closed point are defined from the underlying local ring.

Given a normal modification of the spectrum and an enumeration of the irreducible components of its special fibre, `toRationalSingularitySituation` packages the corresponding rational singularity data. The record specifies the hypotheses; it does not construct a resolution.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0BGC](https://stacks.math.columbia.edu/tag/0BGC) | `RationalDoublePointSituation` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ResolutionOfSurfaces/RationalDoublePoints/Situation.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 19 declarations of the source file 17 are kept. The 2 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.RationalDoublePointSituation.maximalIdeal`, `AlgebraicGeometry.RationalDoublePointSituation.residueField`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
