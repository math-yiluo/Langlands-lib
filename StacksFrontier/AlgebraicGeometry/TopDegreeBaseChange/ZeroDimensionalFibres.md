# Higher direct image stalk vanishing at a zero-dimensional fibre

Module `StacksFrontier.AlgebraicGeometry.TopDegreeBaseChange.ZeroDimensionalFibres`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

On an affine scheme the cohomology of a quasi-coherent module vanishes in positive degrees (`isZero_rightDerivedPlus_moduleGlobalSections_of_isAffine`, Tag 01XB, read off the acyclicity of global sections). For a proper morphism with all fibres of dimension at most zero and affine target, properness and the fibre bound imply finiteness (Zariski's main theorem, Tag 02OH). Hence the source is affine, and positive-degree cohomology of any quasi-coherent module vanishes (`cohomology_vanishing_of_forall_topologicalKrullDim_fiber_le_zero`). Its statement is the hypothesis `hcoh` of `isZero_stalk_rightDerivedPlus_of_cohomology_vanishing` (file `AffineBaseCohomology`) at d = 0.

The tagged conclusion `isZero_stalk_rightDerivedPlus_of_fiber_dimension_le_zero` proves part (1) of 0E7D at a point whose fibre has dimension at most zero: the positive-degree higher direct images `Rⁱ f_* F` of a quasi-coherent module have zero stalk there. It is `isZero_stalk_rightDerivedPlus_of_cohomology_vanishing` at d = 0 with `hcoh` discharged. This pointwise result does not require the bound on every fibre of the original morphism. The module docstring also announces part (2) for d = 0, which is not in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0E7D](https://stacks.math.columbia.edu/tag/0E7D) | `isZero_stalk_rightDerivedPlus_of_fiber_dimension_le_zero` | part (1) for fibre dimension at most `0`, with no further hypothesis |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/TopDegreeBaseChange/ZeroDimensionalFibres.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 4 declarations of the source file 3 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.AlgebraicGeometry.TopDegreeBaseChange.exists_isAffineOpen_vanishing_of_fiber_dimension_le_zero`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
