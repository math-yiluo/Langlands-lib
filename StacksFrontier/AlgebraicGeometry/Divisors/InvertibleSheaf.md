# The ideal sheaf as the negative Cartier twist

Module `StacksFrontier.AlgebraicGeometry.Divisors.InvertibleSheaf`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a closed subscheme D of a scheme X, given by ideal-sheaf data, `negativeTwist` is 𝒪_X(−D), defined as the ideal sheaf ℐ_D. `idealInclusion` is the inclusion ℐ_D → 𝒪_X, the kernel inclusion of 𝒪_X → i_*𝒪_D. Neither definition assumes D to be an effective Cartier divisor. The sheaf 𝒪_X(D), its canonical section, the difference twist, the evaluation pairings and the tensor-power identifications, which the module docstring announces, are not in this file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [01WX](https://stacks.math.columbia.edu/tag/01WX) | `negativeTwist` | (3): O_S(-D) = I_D |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Divisors/InvertibleSheaf.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 12 declarations of the source file 2 are kept. The 10 left out are not needed by the results for which the extract is made: `Stacks.Divisors.canonicalSection`, `Stacks.Divisors.differenceTwist`, `Stacks.Divisors.evalSection_canonicalSection`, `Stacks.Divisors.invertibleSheaf`, `Stacks.Divisors.invertibleSheafIsoNegativeTensorPower`, `Stacks.Divisors.invertibleSheafPairing`, `Stacks.Divisors.invertibleSheafPairing'`, `Stacks.Divisors.isInvertible_invertibleSheaf`, `Stacks.Divisors.negativeTwistIsoNegativeTensorPower`, `Stacks.Divisors.stacksIsInvertible_negativeTwist`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
