# Exterior algebras commute with scalar extension

Module `StacksFrontier.RingTheory.TensorAlgebra.Localization`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a commutative ring `R`, a commutative `R`-algebra `A` and an `R`-module `M`, `ExteriorAlgebra.exists_algEquiv_baseChange` gives an `A`-algebra isomorphism `⋀_A (A ⊗_R M) ≃ A ⊗_R ⋀_R M` taking `ι_A (1 ⊗ m)` to `1 ⊗ ι_R m`.

`LinearMap.baseChange_mul_self_eq_zero`: if every value of a linear map `f : M → B` into an `R`-algebra `B` squares to zero, so does every value of its base change `A ⊗_R M → A ⊗_R B`. Expanding the square of a sum gives `f m · f n + f n · f m = 0`, which kills the mixed terms of a sum of pure tensors. The universal properties of the exterior algebras then give maps in both directions, inverse to each other by their values on generators. Localization is the case `A = S⁻¹R`; neither flatness nor finite generation is assumed.

The module docstring also announces the same statement for tensor and symmetric algebras; those results are not in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0C6F](https://stacks.math.columbia.edu/tag/0C6F) | `ExteriorAlgebra.exists_algEquiv_baseChange` | (3) |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/TensorAlgebra/Localization.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 4 declarations of the source file 2 are kept. The 2 left out are not needed by the results for which the extract is made: `SymmetricAlgebra.exists_algEquiv_baseChange`, `TensorAlgebra.exists_algEquiv_baseChange`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
