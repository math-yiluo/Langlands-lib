# Tensor powers of tensor products

Module `StacksFrontier.AlgebraicGeometry.AmplePullbackPart1.TensorPowerTensor`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

In a monoidal category `Stacks.AmplePullbackPart1.natTensorPowCongr` raises an isomorphism to natural tensor powers by induction. In a braided monoidal category `tensorMuIso` swaps the middle factors of a fourfold product by the braiding. Starting from the inverse of the left unitor in degree zero and applying this interchange at each step gives `(A ⊗ B)^(⊗n) ≅ A^(⊗n) ⊗ B^(⊗n)` for natural `n` (`natTensorPowTensorIso`).

On a scheme, `tensorIsoTensorModules` identifies the monoidal tensor with `Stacks.RelativeVeryAmple.tensorModules`, which is invertible if both factors are (`isInvertibleModule_tensorModules`). For invertible `A`, `natTensorPowIsoTensorPowModule` is the isomorphism given by the equality of the natural and integer tensor powers in nonnegative degree. Transporting the braided comparison through these isomorphisms gives `tensorPowModuleTensorIso` for integer tensor powers at natural exponents of the two invertible modules.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/AmplePullbackPart1/TensorPowerTensor.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
