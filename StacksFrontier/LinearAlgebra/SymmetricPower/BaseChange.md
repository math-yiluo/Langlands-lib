# Base change of symmetric algebras and powers

Module `StacksFrontier.LinearAlgebra.SymmetricPower.BaseChange`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a commutative ring `A`, a commutative `A`-algebra `B` and an `A`-module `M`, `symAlgBaseChangeEquiv` identifies `B ⊗_A Sym_A(M)` with `Sym_B(B ⊗_A M)` as `B`-algebras, sending `b ⊗ ι(m)` to `b · ι(1 ⊗ m)`. The maps come from the universal properties, and are inverse by their values on generators.

The degree-one submodule is the span of those generators, and base change of submodule products commutes with taking powers (`baseChange_pow`). `map_symAlgBaseChangeEquiv_baseChange` therefore computes the transported degree-`n` submodule. Since the homogeneous submodules split as a direct sum, their own scalar extensions identify with their images without a flatness hypothesis. This yields `baseChangeEquiv`, `B ⊗_A Symⁿ_A(M) ≃ₗ[B] Symⁿ_B(B ⊗_A M)`, with the pure-tensor formula `baseChangeEquiv_tmul`.

The module docstring also announces a second form of the comparison in the namespace `SymmetricAlgebra`, through a graded projection; that form is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/LinearAlgebra/SymmetricPower/BaseChange.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 38 declarations of the source file 20 are kept. The 18 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
