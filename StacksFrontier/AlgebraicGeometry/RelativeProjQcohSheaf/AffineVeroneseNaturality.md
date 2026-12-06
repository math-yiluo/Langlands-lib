# Naturality of the comparison with Laurent powers

Module `StacksFrontier.AlgebraicGeometry.RelativeProjQcohSheaf.AffineVeroneseNaturality`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `g : T′ → T` be a scheme morphism and L invertible on T. Two maps compare `g^*(L ^⊗ n)`, formed with natural powers, with the degree-n Laurent piece of `g^*L`: `pullPowCompare` compares after pulling back, and `powComparePull` pulls back the comparison and then uses the Laurent pullback map. Theorem `pullPowCompare_eq_powComparePull` identifies these for every `n ≥ 0`.

In degree zero they agree (`pullPowCompare_zero`), as both reduce to the comparison of the unit objects carried along g. The lemmas `pullPowCompare_succ` and `powComparePull_succ` give the same successor rule, the second assembled from five commuting squares by `rec_step_of_squares`; `eq_of_whiskerRight_rec` then proves equality by induction. The successor rule for the comparison itself is `powCompare_succIso` (and `powCompare_succ` on morphisms). The result is a degreewise comparison, not a full representability theorem. The module docstring says the file proves two halves of the naturality of the Veronese family; the second half, on how the pulled-back map ψ of a quadruple acts on sections, is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/RelativeProjQcohSheaf/AffineVeroneseNaturality.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 15 declarations of the source file 12 are kept. The 3 left out are not needed by the results for which the extract is made: `Stacks.AlgebraicGeometry.RelativeProjQcohSheaf.Twisting.globalSectionHom_pullback`, `Stacks.AlgebraicGeometry.RelativeProjQcohSheaf.Twisting.sectionHom_pullback`, `Stacks.AlgebraicGeometry.RelativeProjQcohSheaf.powCompare_zero_eq`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
