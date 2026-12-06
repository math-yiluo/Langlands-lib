# Signs and the contraction identity for a Koszul differential

Module `StacksFrontier.AlgebraicGeometry.ProjKoszulComplex.SignedKoszul`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For `k : Fin m` and a subset s of `Fin m`, `koszulSign k s`, written ε(k, s), is (−1) to the number of elements of the subset s below k. Adding distinct coordinates in the two possible orders produces opposite products of signs. For a sequence `f : Fin m → B` in a commutative ring and functions c on subsets, `koszulDiffFun f` is the Koszul differential, whose value at t is the sum over k ∈ t of ε(k, t ∖ {k}) f_k c(t ∖ {k}), and `koszulHtpyFun` is the contraction with the i-th coordinate functional, whose value at s is ε(i, s) c(s ∪ {i}) if i ∉ s and 0 otherwise.

If the i-th entry of f is 1, `koszulDiffFun_koszulHtpyFun` proves the contraction identity d(h c) + h(d c) = c. `exists_sum_koszulRatioCoeff_eq` expresses its exactness consequence on the families indexed by subsets of fixed cardinalities: a family killed by the outgoing Koszul matrix is the image of a family in the preceding degree.

The module docstring also lists the count binom(m, j) of the j-element subsets among its results; that count is not in the file.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | III 1.1.8 | `koszulDiffFun_koszulHtpyFun` | special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ProjKoszulComplex/SignedKoszul.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 24 declarations of the source file 23 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.AlgebraicGeometry.ProjKoszulComplex.card_koszulIndex`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
