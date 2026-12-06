# Finite type of module sheaves and powers of ideals

Module `StacksFrontier.AlgebraicGeometry.Coherent.IdealSheafFiniteTypeBridge`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let F be an `𝒪_X`-module on a scheme X and V an affine open. `fromSpecRestrictIso` identifies the restriction of F along `hV.fromSpec` with its restriction to V read on `Spec Γ(X, V)`. Through it, `Stacks.AlgebraicGeometry.FiniteTypeBridge.specModuleLinearEquiv` gives a `Γ(X, V)`-linear isomorphism between `Γ(F, V)` and the module `specModule F hV` of Tag 01XZ (4). Hence `finite_specModule_of_finite_sections`: if `Γ(F, V)` is a finite `Γ(X, V)`-module, so is `specModule F hV`, with no hypothesis on F.

For quasi-coherent F, `isFiniteType_of_finite_sections_affineOpens` shows that F is of finite type as soon as its sections are finite modules on the members of an affine open cover; `isFiniteType_of_finite_sections` is the case of the cover by all affine opens.

For ideal-sheaf data I and n ∈ ℕ: if `I(V)` is finitely generated then so is `I(V)ⁿ`, which is the module of sections of `Iⁿ` over V (`finite_sections_idealPow`). So `isFiniteType_idealPow` says that if every `I(V)` is finitely generated, the sheaf of modules `Iⁿ` is of finite type.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Coherent/IdealSheafFiniteTypeBridge.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
