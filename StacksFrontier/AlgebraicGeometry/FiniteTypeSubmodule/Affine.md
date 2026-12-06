# Finite type on smaller opens and finite affine sections

Module `StacksFrontier.AlgebraicGeometry.FiniteTypeSubmodule.Affine`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`isFiniteType_restrict_of_le` shows that if M|_V is of finite type and W ⊆ V, then M|_W is of finite type. It identifies the latter restriction with the composite of the two restrictions and uses finite type under restriction.

For quasi-coherent M and affine U with M|_U of finite type, `module_finite_sections_of_isFiniteType_restrict` shows that `Γ(M, U)` is a finite module over `Γ(X, U)`. Transfer M|_U to the spectrum of `Γ(X, U)`, identify it with the sheaf associated with its global sections, and use the affine criterion for finite type. The hypothesis is local on U, not finite type on all of X. The basic-open cover and the finitely generated submodule announced in the module docstring are not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/FiniteTypeSubmodule/Affine.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 6 declarations of the source file 3 are kept. The 3 left out are not needed by the results for which the extract is made: `Stacks.AlgebraicGeometry.FiniteTypeSubmodule.exists_fg_submodule_pow_smul_mem`, `Stacks.AlgebraicGeometry.FiniteTypeSubmodule.exists_finite_basicOpen_cover`, `Stacks.AlgebraicGeometry.FiniteTypeSubmodule.exists_finite_basicOpen_cover_and_fg_submodule`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
