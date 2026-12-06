# Spreading a geometric reducedness criterion from the generic fibre

Module `StacksFrontier.RingTheory.GeometricallyIntegral.FibrewiseDense`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For elements `g 1, …, g m` of a ring `B`, `Algebra.mulTuple g : B →ₗ[B] (Fin m → B)` is `b ↦ (g j * b)ⱼ`; its injectivity says that `⋃ⱼ D(g j)` is scheme-theoretically dense in `Spec B`.

## Main results

- `Algebra.eq_zero_of_forall_exists_pow_mul_eq_zero`: if the only element of a ring annihilated by all `g j` is `0`, then the only element annihilated by some power of each `g j` is `0` (induction on the sum of the exponents).
- `Algebra.isReduced_of_mulTuple_injective_of_isReduced_away`: if moreover each `R_{g j}` is reduced, then `R` is reduced.
- `Algebra.exists_ne_zero_smul_ker_eq_zero`: for a Noetherian domain `A`, a finite-type `A`-algebra `B` and `φ : M →ₗ[B] N` with `M` finite, if `φ` is injective after base change to the fraction field, a single nonzero `a : A` kills its kernel.
- `Algebra.exists_ne_zero_forall_injective_lTensor_of_smul_ker_eq_zero`: for `A` a domain, `B` of finite type, `N` finite and the kernel of `φ` killed by `a ≠ 0`, there is `f ≠ 0` such that `φ` stays injective after base change to every `A`-algebra in which `f` is invertible. Generic freeness makes the cokernel flat over `A_f` for a multiple `f` of `a`, and a short exact sequence with flat quotient stays exact after any base change.
- `Algebra.exists_ne_zero_forall_mulTuple_eq_zero_imp_eq_zero`: for `A` a Noetherian domain and `B` of finite type, if no nonzero element of `F ⊗[A] B` (`F` the fraction field) is killed by all `1 ⊗ g j`, there is `f ≠ 0` with the same property in `K ⊗[A] B` for every `A`-algebra `K` in which `f` is invertible. This combines the two previous results applied to `mulTuple g`.
- `Algebra.exists_basicOpen_subset_geometricallyReducedFibreLocus_of_mulTuple`: let `D` be a Noetherian domain and `T` a finite-type `D`-algebra, with `g` as in the previous result over the generic fibre, and suppose `(K ⊗[D] T)_{1 ⊗ g j}` is reduced for every field `K` over `D` and every `j`. Then some nonzero `f : D` has `D(f)` inside `Algebra.geometricallyReducedFibreLocus D T`. The spreading out gives `f`; over a field `K` with `f` invertible, the second result makes `K ⊗[D] T` reduced.

The file also has the auxiliary lemmas `Algebra.mulTuple_apply`, `Algebra.lTensor_mulLeft_apply`, `Algebra.lTensor_mulTuple_eq_zero`, `Algebra.mul_eq_zero_of_lTensor_mulTuple_eq_zero`, `Algebra.flat_baseChange_of_isFinitePresentationFreeAway`, `Algebra.subsingleton_tensorProduct_of_smul_eq_zero` and `Algebra.injective_lTensor_of_injective_lTensor_baseChange`.

## Watch for

The reducedness hypothesis of the last result is assumed, not derived from the generic fibre. The module docstring also announces `Algebra.exists_ne_zero_smul_eq_zero_of_mem_ker` and `Algebra.exists_ne_zero_forall_injective_lTensor_of_forall_exists_smul_eq_zero`, which are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/GeometricallyIntegral/FibrewiseDense.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 20 declarations of the source file 16 are kept. The 4 left out are not needed by the results for which the extract is made: `Algebra.exists_ne_zero_forall_injective_lTensor_of_forall_exists_smul_eq_zero`, `Algebra.exists_ne_zero_smul_eq_zero_of_mem_ker`, `Algebra.exists_pow_smul_eq_zero_of_flat_baseChange`, `Algebra.subsingleton_tensorProduct_of_forall_exists_smul_eq_zero`.
- 1 command that is not a declaration is left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
