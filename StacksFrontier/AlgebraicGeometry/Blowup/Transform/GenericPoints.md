# Generic points of a blowup

Module `StacksFrontier.AlgebraicGeometry.Blowup.Transform.GenericPoints`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For an effective Cartier divisor, `notMem_support_of_mem_genericPoints_of_isEffectiveCartierDivisor` excludes each generic point of an irreducible component from its support. In an affine chart this uses that a regular local generator of the divisor cannot belong to the minimal prime of the generic point. The exceptional divisor of a blowup is effective Cartier. Therefore every generic point of the blowup lies over the complement of the centre. Over that open the blowup is an isomorphism, and generic points correspond under open immersions. `bijOn_genericPoints_blowUpToBase` gives the resulting bijection with the generic points of X outside the support of the centre, for any scheme X and any ideal sheaf data.

The module docstring also announces a finiteness result for the irreducible components of quasi-compact opens of the blowup; it is not in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0BFM](https://stacks.math.columbia.edu/tag/0BFM) | `bijOn_genericPoints_blowUpToBase` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Blowup/Transform/GenericPoints.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 5 declarations of the source file 4 are kept. The 1 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.finite_irreducibleComponents_of_isCompact_blowUp`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
