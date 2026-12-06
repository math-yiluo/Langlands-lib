# Restriction of tensor-power sections to nested open subschemes

Module `StacksFrontier.AlgebraicGeometry.Constructions.ProjChartRatioPullbackLocalMulNested`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For an invertible module M and equal morphisms `k = k′` of schemes, `pullbackNatTensorPowIso_inv_congr` shows on global sections that comparison of pullback powers commutes with transport along the equality. The proof reduces to the identity transport. For `W′ ⊆ W` in T, `restrictCompIso` identifies `M|_W′` with `j^*(M|_W)` for `j : W′ ↪ W`, by composition of pullbacks and the identity of the composite inclusion.

For `n ≥ 0` and a section of `M^(⊗n)` over W, `natTensorPowCongr_restrictPowSection_res` identifies the global section on the open subscheme W′ obtained by restricting to W′, reading it there and transporting by the n-th tensor power of `restrictCompIso`, with the pullback along j of the section read on the open subscheme W. The proof uses compatibility of section pullback with restriction and composition, and the composition law for the tensor-power pullback comparisons.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Constructions/ProjChartRatioPullbackLocalMulNested.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
