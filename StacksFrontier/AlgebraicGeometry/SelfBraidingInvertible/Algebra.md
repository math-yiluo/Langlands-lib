# Symmetry of pure tensors from rank-one identities

Module `StacksFrontier.AlgebraicGeometry.SelfBraidingInvertible.Algebra`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a finite family `c i` in a commutative ring `R` with `∑ i, c i = 1`, `eq_zero_of_sq_smul_eq_zero` shows that an element `D` of an `R`-module killed by every `c i * c i` is zero: each `c i` lies in the radical of the annihilator of `D`, hence so does `1`.

`tmul_comm_of_rankOne`: let `M` be an `R`-module with functions `f i : M → R`, elements `z i : M` and scalars `c i` such that `∑ i, c i = 1` and `f i v • z i = c i • v` for every `i` and `v`. Then `v ⊗ₜ w = w ⊗ₜ v` for all `v w : M`. Multiplying `v ⊗ₜ w` by `c i * c i` gives `(f i v * f i w) • (z i ⊗ₜ z i)`, symmetric in `v` and `w`; the first result kills the difference. The `f i` need not be linear.

The module docstring also lists the triviality of the self-braiding in `ModuleCat R` as a result; it is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/SelfBraidingInvertible/Algebra.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 3 declarations of the source file 2 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.SelfBraidingInvertible.braiding_eq_id_of_tmul_comm`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
