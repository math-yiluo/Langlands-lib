# The blowup of a scheme in a quasi-coherent ideal

Module `StacksFrontier.AlgebraicGeometry.Blowup.ReesAlgebra.BlowUp`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

The blowup of a scheme `X` in a quasi-coherent ideal sheaf `I` is the relative `Proj` of the Rees algebra, the direct sum of the powers `Iⁿ` over `n ≥ 0`, and its exceptional divisor is the inverse image of the closed subscheme cut out by `I`. The file makes these definitions, all abbreviations; it proves nothing.

## Definitions

- `reesSituation I`: the Rees algebra of `I` (the chosen datum `reesAlgebraData I`) packaged as a relative `Proj` situation: commutative, zero in negative degrees, quasi-coherent in each degree.
- `blowUp I`: the relative `Proj` of that situation; `blowUpToBase I : blowUp I ⟶ X` its structure morphism.
- `exceptionalIdeal I`: the inverse image of `I` along `blowUpToBase I`, an ideal sheaf on the blowup; `exceptionalDivisor I` is the closed subscheme it defines.

## Watch for

- The relative `Proj` is the library's construction `Stacks.RelativeProj.Situation.relativeProj`, not Mathlib's.
- That the exceptional ideal is an effective Cartier divisor is not proved here.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [01OG](https://stacks.math.columbia.edu/tag/01OG) | `blowUp` | blowup morphism |
| [01OG](https://stacks.math.columbia.edu/tag/01OG) | `blowUpToBase` | blowup morphism |
| [01OG](https://stacks.math.columbia.edu/tag/01OG) | `exceptionalIdeal` | exceptional ideal sheaf |
| [01OG](https://stacks.math.columbia.edu/tag/01OG) | `exceptionalDivisor` | exceptional divisor scheme |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 2 XII 4.2 | `reesSituation` | partial |
| EGA | II 8.1.3 | `blowUp` | qcoh ideal case |
| EGA | IV 19.4.1 | `blowUp` | X'=Proj(⊕J^n) |
| EGA | II 8.1.3 | `blowUpToBase` | qcoh ideal case |
| EGA | IV 19.4.1 | `blowUpToBase` | structural morphism f |
| EGA | IV 19.4.1 | `exceptionalDivisor` | Y'=f^{-1}(Y) |
| SGA | 7 XVIII 2.1 | `exceptionalDivisor` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Blowup/ReesAlgebra/BlowUp.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 7 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
