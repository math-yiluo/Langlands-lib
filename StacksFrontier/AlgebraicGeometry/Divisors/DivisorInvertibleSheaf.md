# The invertible sheaf and canonical section of a divisor

Module `StacksFrontier.AlgebraicGeometry.Divisors.DivisorInvertibleSheaf`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a closed subscheme `D`, `negativeTwist'` is its ideal sheaf and `invertibleSheaf'` is the sheaf of linear maps from that ideal sheaf to the structure sheaf. If `D` is an effective Cartier divisor, its ideal sheaf is invertible; the instance `isInvertible_negativeTwist` records this at the index used here, and `isTensorInvertible_negativeTwist` restates it in the library's second spelling of invertibility. Evaluation pairs the dual with the ideal sheaf to give the tensor unit, so `invertibleSheaf_isInvertible` gives invertibility of `𝒪_X(D)` as well.

The canonical section `canonicalSection'` is the ideal inclusion viewed as a section of the dual. On each open its component is the restricted inclusion, and these components are compatible with further restriction.

The module docstring also announces the sheaf `𝒪_X(D - D')` and the identifications of `𝒪_X(D)` and of the ideal sheaf as each other's inverse tensor powers; these are not in this file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [01WX](https://stacks.math.columbia.edu/tag/01WX) | `negativeTwist'` | part (3): negative twist |
| [01WX](https://stacks.math.columbia.edu/tag/01WX) | `invertibleSheaf'` | part (1): associated sheaf |
| [01WX](https://stacks.math.columbia.edu/tag/01WX) | `invertibleSheaf_isInvertible` | part (1): invertibility |
| [01WX](https://stacks.math.columbia.edu/tag/01WX) | `canonicalSection'` | part (2): canonical section |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Divisors/DivisorInvertibleSheaf.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 13 declarations of the source file 9 are kept. The 4 left out are not needed by the results for which the extract is made: `Stacks.Divisors.differenceTwist'`, `Stacks.Divisors.invertibleSheafIsoInverseIdeal`, `Stacks.Divisors.isTensorInvertible_invertibleSheaf`, `Stacks.Divisors.negativeTwistIso`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
