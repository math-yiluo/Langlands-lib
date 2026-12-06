# The grading of the symmetric algebra by symmetric powers

Module `StacksFrontier.Algebra.Category.ModuleCat.Sheaf.SymmetricAlgebraGrading`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `R` be a commutative ring and `M` an `R`-module. With `Symⁿ_R(M)` realised as the submodule `(range ι)ⁿ` of the symmetric algebra `Sym_R(M)` (`SymPow.symmetricPower n R M`), the file shows that these submodules make `Sym_R(M)` an `ℕ`-graded `R`-algebra, so that `⨁ n, Symⁿ_R(M) → Sym_R(M)` is an isomorphism.

## Main definitions and results

- `SymmetricAlgebra.gradedAlgebra` (instance): `GradedAlgebra (fun n : ℕ => Symⁿ_R(M))`, with the induced `DirectSum.Decomposition`.
- `SymmetricAlgebra.GradedAlgebra.ι` and `SymmetricAlgebra.GradedAlgebra.liftι`: `ι` into the degree-one summand, and its extension to an algebra map `Sym_R(M) → ⨁ n, Symⁿ_R(M)`; `liftι_eq` says it sends an element of `Symⁿ` to itself in degree `n`.
- `directSumSymmetricPowerEquiv`: the linear equivalence `(⨁ n, Symⁿ_R(M)) ≃ₗ[R] Sym_R(M)`.
- `symmetricPower_mul_symmetricPower_le`: `Symᵐ · Symⁿ ⊆ Symᵐ⁺ⁿ`.
- `prod_ι_mem` and `symmetricPower_eq_span_prod_ι`: products of `n` degree-one generators lie in `Symⁿ` and span it, so a linear map out of `Symⁿ` is determined by its values on them.
- `symmetricPowerZeroEquiv`: `R ≃ₗ[R] Sym⁰_R(M)`, via the algebra map.

## Proofs

The map `liftι` comes from the universal property of the symmetric algebra, with no side condition since the direct sum is commutative, and `liftι_eq` is proved by induction on powers of a submodule.

## Watch for

- `Symⁿ` here is a submodule of `Sym_R(M)`, not a quotient of a tensor power.

## References

Tag 01CH; Section 17.21 (Tag 01CF). The module docstring cites Tags 01CG and 01CH for the spanning lemma, since they state their comparisons on products of generators.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | II 1.7.1 | `gradedAlgebra` |  |
| EGA | II 1.7.1 | `directSumSymmetricPowerEquiv` | direct-sum decomposition |
| EGA | II 1.7.1 | `symmetricPower_mul_symmetricPower_le` | partial |
| SGA | 3 VIIB 1.2.4 | `symmetricPower_mul_symmetricPower_le` | partial |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Category/ModuleCat/Sheaf/SymmetricAlgebraGrading.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 14 declarations of the source file 13 are kept. The 1 left out are not needed by the results for which the extract is made: `SymmetricAlgebra.directSumSymmetricPowerEquiv_lof`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 4 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
