# Sums of effective Cartier divisors

Module `StacksFrontier.AlgebraicGeometry.Divisors.EffectiveCartier.Sum`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For two effective Cartier ideal sheaves I and J on a scheme X, `AlgebraicGeometry.isEffectiveCartierDivisor_mul` proves that IJ cuts out an effective Cartier divisor. At each point, choose affine neighborhoods on which I and J have nonzerodivisor generators, then shrink to a common affine basic open. The product of the restricted generators generates IJ there and is a nonzerodivisor. The restriction step uses `AlgebraicGeometry.isRegular_res_of_isAffineOpen`: a nonzerodivisor section on an affine open stays a nonzerodivisor on any smaller open, by localization at stalks and detection of zero sections on germs.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [01WU](https://stacks.math.columbia.edu/tag/01WU) | `isEffectiveCartierDivisor_mul` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Divisors/EffectiveCartier/Sum.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
