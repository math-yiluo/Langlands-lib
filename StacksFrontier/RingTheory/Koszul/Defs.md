# Koszul complexes and Koszul regularity

Module `StacksFrontier.RingTheory.Koszul.Defs`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

A linear functional on a module acts by contraction on its exterior powers, lowering degree by one and squaring to zero. `Koszul.complex` packages the resulting chain complex. For a finite sequence of ring elements, `seqDual` takes the corresponding functional in the standard basis and `seqComplex` its Koszul complex, which vanishes beyond the length of the sequence.

The coefficient version `seqComplexTensor f M` tensors each term with a module M. `Koszul.IsKoszulRegular` and `Koszul.IsKoszulRegularOn` require zero homology in every positive degree, `Koszul.IsH1Regular` and `Koszul.IsH1RegularOn` only in degree one. `Koszul.isKoszulRegularOn_self_iff` and `Koszul.isH1RegularOn_self_iff` show that the predicates with coefficients in the ring itself agree with the plain ones, through the degreewise right unitor `Koszul.seqComplexTensorSelfIso`.

The module docstring also names a formula for contraction on a wedge of vectors, which is not in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0623](https://stacks.math.columbia.edu/tag/0623) | `seqDual` |  |
| [0623](https://stacks.math.columbia.edu/tag/0623) | `seqComplex` |  |
| [062E](https://stacks.math.columbia.edu/tag/062E) | `IsKoszulRegularOn` | (1) |
| [062E](https://stacks.math.columbia.edu/tag/062E) | `IsH1RegularOn` | (2) |
| [062E](https://stacks.math.columbia.edu/tag/062E) | `IsKoszulRegular` | (3) |
| [062E](https://stacks.math.columbia.edu/tag/062E) | `IsH1Regular` | (4) |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | III 1.1.1 | `seqComplex` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Koszul/Defs.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 30 declarations of the source file 28 are kept. The 2 left out are not needed by the results for which the extract is made: `Koszul.contraction_ιMulti`, `Koszul.seqDual_eq_sum_smul_proj`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
