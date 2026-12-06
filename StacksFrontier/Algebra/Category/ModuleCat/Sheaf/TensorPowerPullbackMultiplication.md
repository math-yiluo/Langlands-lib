# Multiplicativity of pullback of integral tensor powers

Module `StacksFrontier.Algebra.Category.ModuleCat.Sheaf.TensorPowerPullbackMultiplication`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `f : X → Y` be a morphism of ringed spaces and L an invertible `𝒪_Y`-module sheaf. Write `c_n : f^*(L^(⊗n)) ≅ (f^*L)^(⊗n)` for `Stacks.TensorPowerPullback.pullbackIntPowIso`, `d_(M, N) : f^*(M ⊗ N) ≅ f^*M ⊗ f^*N` for `pullbackTensorator`, and `μ_(n, m)^L : L^(⊗n) ⊗ L^(⊗m) ≅ L^(⊗(n + m))` for the coherent multiplication. For all `n, m ∈ ℤ`, `pullbackIntPowIso_coherentMulIso` proves the equality of forward maps
`c_(n + m) ∘ f^*(μ_(n, m)^L) = μ_(n, m)^(f^*L) ∘ (c_n ⊗ c_m) ∘ d_(L^(⊗n), L^(⊗m)).`

The proof applies `map_coherentMulIso_tensorPowerComparison` to pullback. The hypotheses are provided by `isNaturalLeft_pullback` and `isNaturalRight_pullback` for the two variables, `isAssociative_pullback` and `isSymmetric_pullback` for associativity and symmetry, and `isLeftUnital_pullback` and `isRightUnital_pullback` for the units. The latter use the comparison `pullbackUnitSheafIso : f^*𝒪_Y ≅ 𝒪_X`. Each is a `pullbackTensorComparison_…` lemma of `Stacks.PullbackTensorCoherence`, restated. The result identifies the homogeneous multiplications in all integer degrees, not only the nonnegative ones.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Category/ModuleCat/Sheaf/TensorPowerPullbackMultiplication.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 10 declarations of the source file 8 are kept. The 2 left out are not needed by the results for which the extract is made: `Stacks.TensorPowerPullback.pullbackTensorator_eq_tensorFactorComparison`, `Stacks.TensorPowerPullback.tensorPowerComparison_eq_pullbackIntPowIso`.
- 1 command that is not a declaration is left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
