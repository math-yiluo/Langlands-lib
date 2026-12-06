# The ideal sequence of a closed subscheme

Module `StacksFrontier.AlgebraicGeometry.IdealSheafSequence.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a quasi-coherent sheaf of ideals D : `X.IdealSheafData` on a scheme X, write i : D.subscheme ⟶ X for the inclusion of the closed subscheme it cuts out. `divisorQuotientMap` is the structure-sheaf map 𝒪_X ⟶ i_* 𝒪_D of 𝒪_X-modules, and `divisorIdealMap` is the inclusion of its kernel ℐ_D, the ideal sheaf `Stacks.ClosedImmersion.idealSheaf` of i. `divisorIdeal_shortExact` proves that 0 ⟶ ℐ_D ⟶ 𝒪_X ⟶ i_* 𝒪_D ⟶ 0, with these two maps, is short exact (stated as the existence of the vanishing of the composite together with short exactness). The quotient map is an epimorphism because i is a closed immersion (the instance `epi_divisorQuotientMap`); its kernel therefore gives the short exact sequence. Neither an effective Cartier condition nor invertibility of ℐ_D is needed or asserted.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0C6K](https://stacks.math.columbia.edu/tag/0C6K) | `divisorIdeal_shortExact` | divisor_ideal_sequence |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 6 X 5.2.2 | `divisorIdeal_shortExact` | more general |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/IdealSheafSequence/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 5 declarations of the source file 4 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.IdealSheafSequence.divisorQuotientMap_eq`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
