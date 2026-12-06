# Maps between tensor products of associated sheaves

Module `StacksFrontier.AlgebraicGeometry.Scheme.QuasiCoherent.TensorProduct`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

A pair of R-linear maps M → M′ and N → N′ induces, as `AlgebraicGeometry.tildeTensorSheafMap`, a morphism from the tensor product sheaf of the associated sheaves of M and N to that for M′ and N′ on Spec R. The construction tensors the two induced maps on underlying presheaves and applies sheafification. It supplies a morphism, not an identification of the tensor product sheaf with the sheaf associated to a tensor product of modules.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Scheme/QuasiCoherent/TensorProduct.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
