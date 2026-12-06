# Multiplication and cancellation of section ratios

Module `StacksFrontier.AlgebraicGeometry.SectionRingChartMap.Multiplicative`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For L invertible and an open `V ⊆ X_g`, where g is homogeneous, `ratio` gives the function `s/g` for a section s of the same degree. It is unique by trivialization by g on V. The lemma `ratio_mul` multiplies two such ratios using their product denominator, whose nonvanishing open is the intersection of the two original opens.

The additive map `ratioR` projects the section ring to the denominator's degree before taking the ratio. Accordingly `ratioR_mul` applies when each numerator is homogeneous of the matching degree, not to arbitrary ring elements. With denominator `a^n` for `n > 0`, `numMapR_mul` multiplies ratios and `numMapR_pow_mul` cancels the same power of a from numerator and denominator. The power identities identify the tensor powers of a with the corresponding powers in the section ring.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/SectionRingChartMap/Multiplicative.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 31 declarations of the source file 28 are kept. The 3 left out are not needed by the results for which the extract is made: `Stacks.SectionRingChartMap.numMap_mul`, `Stacks.SectionRingChartMap.numMap_powSec_mul`, `Stacks.SectionRingChartMap.ratio_zero`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
