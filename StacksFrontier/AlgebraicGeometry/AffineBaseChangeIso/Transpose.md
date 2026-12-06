# The transpose of a linear map under extension of scalars

Module `StacksFrontier.AlgebraicGeometry.AffineBaseChangeIso.Transpose`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a homomorphism β : A ⟶ A′ of commutative rings, `transposeExtend` sends an A-linear map u : M ⟶ P, with P regarded by restriction as an A-module, to its A′-linear transpose A′ ⊗_A M ⟶ P. The extension–restriction adjunction gives the formula `transposeExtend_one_tmul`: 1 ⊗ m maps to u m. If the transpose is invertible and i : M₀ ⟶ M is invertible, `isIso_transposeExtend_comp` gives invertibility for the transpose of i ≫ u, since it factors as extension of i followed by the original transpose.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/AffineBaseChangeIso/Transpose.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
