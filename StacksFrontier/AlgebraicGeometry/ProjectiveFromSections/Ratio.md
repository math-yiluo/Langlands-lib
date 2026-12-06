# Ratios and nonvanishing opens for sections of an invertible sheaf

Module `StacksFrontier.AlgebraicGeometry.ProjectiveFromSections.Ratio`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For an invertible module L on X, a section s gives a basis on its nonvanishing open `nvOpen`. On any smaller open, `div` writes a section as a multiple of s, with the scalar recovered by uniqueness. For a family sᵢ the open `nvCover` at i is the nonvanishing open of sᵢ and `ratio` gives sₖ/sᵢ there. On any open inside the nonvanishing opens of both sᵢ and sⱼ, `ratio_cocycle` proves sₖ/sᵢ=(sⱼ/sᵢ)(sₖ/sⱼ). The proof multiplies by the basis section on the overlap and uses injectivity. Its case k = i is `resO_ratio_mul_resO_ratio`, (sⱼ/sᵢ)(sᵢ/sⱼ) = 1; the module docstring also announces that the ratios out of sᵢ span the unit ideal and the transition factor packaged as a unit, which are not in the file.

`GeneratesStalks` requires the germs of the family to generate the whole stalk at each point. `isOpenCover_nvCover_of_generatesStalks` deduces a cover: if no section is nonvanishing at a point, all the germs and their span lie in its maximal ideal times the invertible stalk, a proper submodule. This works for arbitrary index types and gives one direction, from stalk generation to a cover.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | 0 5.1.1 | `GeneratesStalks` |  |
| SGA | 6 II 2.1.1 | `GeneratesStalks` | special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ProjectiveFromSections/Ratio.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 27 declarations of the source file 22 are kept. The 5 left out are not needed by the results for which the extract is made: `Stacks.ProjectiveFromSections.isUnit_resO_ratio`, `Stacks.ProjectiveFromSections.resO_mul`, `Stacks.ProjectiveFromSections.span_range_ratio`, `Stacks.ProjectiveFromSections.transUnit`, `Stacks.ProjectiveFromSections.transUnit_val`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 2 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
