# Quasi-regular sequences on a module

Module `StacksFrontier.RingTheory.Sequence.QuasiRegular.Defs.Defs`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`RingTheory.Sequence.IsQuasiRegular` asks that the canonical map from the polynomial model with coefficients in the quotient module to the associated graded module of the sequence's ideal be bijective. `isQuasiRegular_map_iff` spells out the test for the image of a list in an algebra, keeping the indexing set of the original list.

Stacks Project Tag 061N gives the canonical map.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [061P](https://stacks.math.columbia.edu/tag/061P) | `IsQuasiRegular` |  |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | 0 15.1.7 | `IsQuasiRegular` | quasi-regular half |
| EGA | 0 15.1.4 | `IsQuasiRegular` | M-quasi-regular |
| EGA | 0 15.2.2 | `IsQuasiRegular` | special case |
| EGA | IV 19.5.1 | `IsQuasiRegular` |  |
| EGA | IV 19.5.5.2 | `IsQuasiRegular` | more general |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Sequence/QuasiRegular/Defs/Defs.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 5 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
