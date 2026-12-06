# Finite relations over an affine open

Module `StacksFrontier.AlgebraicGeometry.CoherentOfFiniteType.Affine`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For an affine open V ⊆ X, `specEquiv` composes the equivalence from modules on the slice site at V to modules on V with `restrictEquivOfIso`, restriction of modules along an isomorphism of schemes, here the inverse of V ≅ Spec Γ(X, V). It identifies the structure sheaves, restrictions of modules, and free modules via `specEquivUnit`, `specEquivObj`, and `specEquivFree`; `generatingSectionsInverse` transports generating sections back with their index type unchanged.

If A is Noetherian, `exists_generatingSections_kernel_free_spec` gives finitely many global generating sections of the kernel of any map from a finite free sheaf to a quasi-coherent sheaf on Spec A. Write the target as a tilde sheaf and lift the map to an A-linear map out of `I →₀ A`, with I finite. The linear kernel is finite by Noetherianity, and the tilde functor preserves the kernel and sends its finite module generators to generating sections (`exists_generatingSections_tilde`). `isFiniteType_kernel_free_isAffineOpen` transports this result to the slice site of an affine open of a locally Noetherian scheme. The target itself need not be of finite type.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/CoherentOfFiniteType/Affine.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
