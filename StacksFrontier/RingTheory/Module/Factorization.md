# Factorization of a dominating module map

Module `StacksFrontier.RingTheory.Module.Factorization`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `R : Type u` be a commutative ring that is `v`-small, and let `f : M → N` and `g : M → M'` be linear maps of `R`-modules in `Type v` such that `Coker(f) = N ⧸ range f` is finitely presented. `LinearMap.forall_ker_rTensor_le_iff_exists_eq_comp` (Stacks 059D), a restatement of `Stacks.Modules.FactorizationCriterion.solution`: `Ker(f ⊗ id_Q) ⊆ Ker(g ⊗ id_Q)` for every `R`-module `Q : Type v` if and only if `g = h ∘ f` for some `h : N → M'`.

The converse direction is immediate by tensoring the factorization. For the forward direction, form the pushout `N' = (M' × N) ⧸ {(g x, −f x)}` with maps `f' : M' → N'` and `g' : N → N'`. Right exactness of the tensor product gives `Ker(f' ⊗ id_Q) = (g ⊗ id_Q)(Ker(f ⊗ id_Q))`, so the kernel containments make every `f' ⊗ id_Q` injective, and `f'` itself injective (take `Q = Shrink R`). The sequence `0 → M' → N' → Coker(f) → 0` is then exact and universally injective with finitely presented cokernel, hence split (Stacks 058L, through `Function.Exact.split_iff_forall_rTensor_injective`); a retraction `r` of `f'` gives `h = r ∘ g'`. The pushout and its lemmas are private.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [059D](https://stacks.math.columbia.edu/tag/059D) | `LinearMap.forall_ker_rTensor_le_iff_exists_eq_comp` | Domination is spelled out as containment of the kernels of the tensored maps. |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Module/Factorization.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
