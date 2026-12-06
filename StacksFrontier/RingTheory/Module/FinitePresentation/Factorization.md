# Finitely presented factors preserving vanishing of a tensor

Module `StacksFrontier.RingTheory.Module.FinitePresentation.Factorization`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`LinearMap.exists_finitePresentation_factorization_of_rTensor_apply_eq_zero` (Stacks 059L), a restatement of `Stacks.FinitePresentation.Factorization.solution`: let `R : Type u` be a commutative ring that is `v`-small, `P` a finitely presented and `M` an arbitrary `R`-module in `Type v`, `Q` an `R`-module in any universe, `f : P → M` linear and `x ∈ P ⊗[R] Q` with `(f ⊗ id_Q)(x) = 0`. Then there are a finitely presented `R`-module `P' : Type v` and maps `f' : P → P'`, `g : P' → M` with `f = g ∘ f'` and `(f' ⊗ id_Q)(x) = 0`. The factorization is chosen for the given `x`, not for all elements of the kernel at once.

The proof goes in two stages. Since `M ⊗ Q` is the colimit of `M₂ ⊗ Q` over the finitely generated submodules `M₂` of `M`, the image of `x` already vanishes in `M₂ ⊗ Q` for some finitely generated `M₂` containing the range of `f`. Writing `M₂ = Rᵏ ⧸ K` and lifting `P → M₂` along a presentation of `P`, the relations of `P` and a witness of the vanishing involve finitely many elements of `K`; they span a finitely generated `K₁ ≤ K`, and `P' = Rᵏ ⧸ K₁` works. `Shrink` moves `P'` from the universe of `R` to `Type v`, which is where `Small.{v} R` is used.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [059L](https://stacks.math.columbia.edu/tag/059L) | `LinearMap.exists_finitePresentation_factorization_of_rTensor_apply_eq_zero` | The kernel conditions are elementwise, `x` being a single element; `f` factors through `f'` by the pinned equation `f = g ∘ₗ f'`. |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Module/FinitePresentation/Factorization.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
