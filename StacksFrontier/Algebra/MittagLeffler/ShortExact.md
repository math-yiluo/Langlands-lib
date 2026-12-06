# Mittag-Leffler modules in universally exact sequences

Module `StacksFrontier.Algebra.MittagLeffler.ShortExact`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `R` be a commutative ring. The Mittag-Leffler condition here is written out as condition (1) of Tag 059E: each map `f : P → M` from a finitely presented module has a map `g : P → Q` to a finitely presented module such that the kernels of `f ⊗ id_T` and `g ⊗ id_T` coincide for every test module `T`.

`Function.Exact.mittagLeffler_M₁_and_mittagLeffler_M₂_of_forall_rTensor_injective`, also stated as `Stacks.MittagLeffler.UniversallyExact.solution`, takes an exact pair `f₁ : M₁ → M₂`, `f₂ : M₂ → M₃` with `f₂` surjective and `f₁ ⊗ id_T` injective for every `T`. It proves that if `M₂` is Mittag-Leffler then so is `M₁`, and that if both `M₁` and `M₃` are Mittag-Leffler then so is `M₂`. The first implication in the proof uses only universal injectivity of `f₁`; no separate injectivity hypothesis is needed. The statement fixes the module and test universes to `Type v` and assumes `Small.{v} R`.

The proof uses Tag 059M to turn the conditions into injectivity of the comparison map `TensorProduct.piRightHom R R M Q : M ⊗[R] (∀ α, Q α) → ∀ α, M ⊗[R] Q α` for every family `Q`. Its naturality in `M` (the private `piRightHom_comp_rTensor`) gives a commutative diagram from the two tensored sequences. For the first implication, injectivity for `M₂` and of `f₁ ⊗ id` gives injectivity for `M₁` (`piRightHom_injective_of_rTensor_injective`, for any universally injective map); for the second, a chase using right exactness of the tensor product gives injectivity for `M₂` (`piRightHom_injective_of_exact`).

Later module docstrings in the file describe passing the condition to a quotient by a finitely generated submodule (Tag 0EGI); that result is not in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [059N](https://stacks.math.columbia.edu/tag/059N) | `Function.Exact.mittagLeffler_M₁_and_mittagLeffler_M₂_of_forall_rTensor_injective` | Mittag-Leffler is spelled out inline as condition (1) of 059E, as in 059M and 05CQ; universal exactness is `h`, `h₂` and injectivity of `f₁ ⊗ id_T` for every `T`, as in 058K (1). The two items are the two conjuncts. |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/MittagLeffler/ShortExact.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 9 declarations of the source file 6 are kept. The 3 left out are not needed by the results for which the extract is made: `Module.mittagLeffler_of_surjective`, `Stacks.MittagLeffler.FgKernelQuotient.piRightHom_injective_of_exact`, `Stacks.MittagLeffler.FgKernelQuotient.solution`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
