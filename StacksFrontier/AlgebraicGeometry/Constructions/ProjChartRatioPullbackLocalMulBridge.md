# Agreement of tensor-power pullback comparisons

Module `StacksFrontier.AlgebraicGeometry.Constructions.ProjChartRatioPullbackLocalMulBridge`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For `k : Y′ → Y`, an invertible module M on Y, and `n ≥ 0`, `pullbackIntPowIso_comp_powCompare_inv_eq` identifies two maps from the pullback of the n-th natural tensor power to the n-th natural tensor power of the pullback: the comparison `pullbackIntPowIso` of the integer powers, conjugated by `powCompare` on source and target, equals the inverse of `pullbackNatTensorPowIso`. The proof uses the pullback naturality square for `powCompare` and the definitional agreement of the integer-power and Laurent-piece comparisons.

At the inclusion `U ↪ Y`, `restrictNatTensorPowIso_hom_eq` specializes this comparison. By substitution, `restrictPowSection_eq'` writes the global section on U associated to `x ∈ Γ(U, M^(⊗n))` as the ordinary restriction transported by that inverse comparison.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Constructions/ProjChartRatioPullbackLocalMulBridge.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
