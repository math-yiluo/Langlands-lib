# Calculating ideal-power multiples on affine opens

Module `StacksFrontier.AlgebraicGeometry.FormalGeometry.AdicInverseSystem.Sections`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a module M and an affine open U, `affineSectionsEquiv` compares Γ(M,U) with global sections after restriction along Spec Γ(X,U) → X; it is linear over Γ(X,U) and natural in M. On the affine basis, `submodule_le_of_affine` tests inclusion of submodules, and `surjective_app_of_epi_of_isAffineOpen` shows that an epimorphism of quasi-coherent modules is surjective on affine sections.

For M quasi-coherent, `idealPowerMultiple_toSubmodule_obj_affine` proves (IⁿM)(U) = I(U)ⁿΓ(M,U). One inclusion follows from the defining least-submodule property. For the other, M is restricted to Spec Γ(X,U), where it is the module associated with Γ(M,U); the quotient of Γ(M,U) by its Iⁿ-multiples gives a map from M to the pushforward along Spec Γ(X,U) → X of the associated quotient module. That pushforward is annihilated by Iⁿ on every affine open, so IⁿM lies in the kernel, and a section of IⁿM over U therefore lies in I(U)ⁿΓ(M,U). The description of the transition maps of an adic inverse system on affine sections, announced in the module docstring, is not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/FormalGeometry/AdicInverseSystem/Sections.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 12 declarations of the source file 10 are kept. The 2 left out are not needed by the results for which the extract is made: `Stacks.Algebraization.AdicInverseSystem.sectionsQuotientEquiv`, `Stacks.Algebraization.submodule_eq_of_iso`.
- 1 command that is not a declaration is left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
