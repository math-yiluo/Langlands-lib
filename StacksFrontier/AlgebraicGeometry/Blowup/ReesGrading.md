# The grading of the Rees algebra

Module `StacksFrontier.AlgebraicGeometry.Blowup.ReesGrading`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For an ideal `I` in a commutative ring `R`, the degree-`n` piece `reesGrading I n` of the Rees algebra consists of the polynomials supported only in degree `n`. Coefficient extraction gives an `R`-linear equivalence `reesGradingEquivPow` with Iⁿ, inverse to sending `a` to a·tⁿ. Multiplication adds degrees, and finite support of polynomials yields the direct-sum decomposition, giving the graded Rees algebra of [Stacks Project, Tag 052Q](https://stacks.math.columbia.edu/tag/052Q), part (1) (`instGradedAlgebraReesGrading`).

The degree-zero ring is identified with `R` by the constant polynomials (`reesGradingZeroEquiv`). The degree-one elements are the monomials a·t with a ∈ I, and they generate the Rees algebra over `R` (`adjoin_reesGrading_one_eq_top`) or equivalently over its degree-zero part (`adjoin_reesGradingZero_reesGrading_one_eq_top`).

The module docstring also lists a description of the degree-`n` piece as the image of Iⁿ; it is not in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [052Q](https://stacks.math.columbia.edu/tag/052Q) | `instGradedAlgebraReesGrading` | (1) the blowup (Rees) algebra Bl_I(R) = ⨁ₙ Iⁿ as a graded R-algebra: `reesAlgebra I` graded by `reesGrading I`, degree n part ≅ Iⁿ (`reesGradingEquivPow`) |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | III 4.1.7.7 | `instGradedAlgebraReesGrading` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Blowup/ReesGrading.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 26 declarations of the source file 24 are kept. The 2 left out are not needed by the results for which the extract is made: `Stacks.Blowup.reesComponent_eq_self`, `Stacks.Blowup.reesGrading_eq_range`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
