# Relative ampleness implies quasi-separatedness

Module `StacksFrontier.AlgebraicGeometry.RelativeAmple.GradedDirectImage`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

If an invertible module L on X is ample relative to `f : X → S`, then f is quasi-separated (`Stacks.RelativeAmple.IsRelativelyAmple.quasiSeparated`). The proof uses separatedness of a morphism with a relatively ample invertible module, then the implication from separatedness to quasi-separatedness. This is the quasi-separatedness clause of Tag 01VJ (5), not a construction of the graded direct image. The module docstring also announces the homogeneous pieces of the graded direct image, their quasi-coherence and the equality U(ψ) = X; these are not in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [01VJ](https://stacks.math.columbia.edu/tag/01VJ) | `IsRelativelyAmple.quasiSeparated` | (5), the quasi-separatedness assertion: a morphism carrying a relatively ample invertible module is quasi-separated |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/RelativeAmple/GradedDirectImage.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 9 declarations of the source file 1 are kept. The 8 left out are not needed by the results for which the extract is made: `Stacks.RelativeAmple.exists_pos_section_mem_nonvanishingOpenOn`, `Stacks.RelativeAmple.gradedDirectImage`, `Stacks.RelativeAmple.gradedDirectImage_natCast`, `Stacks.RelativeAmple.iSup_nonvanishingOpenOn_eq_top`, `Stacks.RelativeAmple.isQuasicoherent_gradedDirectImage`, `Stacks.RelativeAmple.isQuasicoherent_gradedDirectImage_of_isRelativelyAmple`, `Stacks.RelativeAmple.isZero_gradedDirectImage_of_neg`, `Stacks.RelativeAmple.sections_gradedDirectImage`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
