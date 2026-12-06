# Transporting the tensor–internal Hom adjunction across the braiding

Module `StacksFrontier.Algebra.Category.ModuleCat.Presheaf.InternalHomMonoidalComparison`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a category `C` with object universe `u` and morphism universe `v`, let `O` be a presheaf of commutative rings and `M` an `O`-module presheaf, both valued in universe `max u v w`. The isomorphism `Stacks.PresheafOfModules.InternalHom.tensoringRightIsoTensorLeft` identifies `- ⊗ M` with `M ⊗ -` using the braiding componentwise.

The adjunction `Stacks.PresheafOfModules.InternalHom.tensorLeftInternalHomAdjunction` has `M ⊗ -` as left adjoint and `internalHom O M -` (the functor `internalHomSecondFunctor O M`) as right adjoint. It transports the adjunction `presheafTensorHomAdjunction O M` for `- ⊗ M` along that natural isomorphism. The module docstring also announces the identification of this internal Hom with the monoidal-closed internal Hom `PresheafOfModules.ihom M N`; it is not in this file.

Reference: Stacks Project, Tag 03EO.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Category/ModuleCat/Presheaf/InternalHomMonoidalComparison.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 4 declarations of the source file 2 are kept. The 2 left out are not needed by the results for which the extract is made: `Stacks.PresheafOfModules.InternalHom.ihomIsoInternalHom`, `Stacks.PresheafOfModules.InternalHom.ihomIsoInternalHomFunctor`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
