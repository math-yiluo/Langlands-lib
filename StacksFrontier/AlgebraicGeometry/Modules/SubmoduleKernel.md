# Embedded and categorical kernels of module-sheaf maps

Module `StacksFrontier.AlgebraicGeometry.Modules.SubmoduleKernel`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a morphism `f : M ⟶ N` of sheaves of modules on a ringed site, the sectionwise kernel defines an embedded submodule of M. Its inclusion is monic (`Stacks.AlgebraicGeometry.mono_ι`) and composes with f to zero (`kernelSubmodule_ι_comp`). The induced map to the categorical kernel is invertible (`isIso_kernelSubmodule_lift`): evaluation preserves kernels, so on each object the map identifies both kernels with the kernel of the linear map on sections. An isomorphism on every object is an isomorphism of sheaves (`isIso_of_isIso_val_app`).

For modules on a scheme, `AlgebraicGeometry.SheafOfModules.Submodule.asModules` and `ιModules` view an embedded submodule and inclusion in that category. `isIso_kernelLift` and `kernelIso` restate the kernel comparison there, the latter with forward map the lift of the inclusion (`kernelIso_hom`).

On a general site the comparison is stated only as `isIso_kernelSubmodule_lift`; the packaged isomorphism there, the zero morphism out of a submodule and the compatibility of the isomorphism with the two inclusions, which the module docstring lists, are not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Modules/SubmoduleKernel.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 19 declarations of the source file 12 are kept. The 7 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.SheafOfModules.Submodule.eq_zero_of_ιModules_app_eq_zero`, `AlgebraicGeometry.SheafOfModules.Submodule.kernelIso_hom_comp_ι`, `AlgebraicGeometry.SheafOfModules.Submodule.mem_of_ιModules_app`, `AlgebraicGeometry.SheafOfModules.Submodule.zeroHom`, `AlgebraicGeometry.SheafOfModules.Submodule.zeroHom_eq_zero`, `Stacks.AlgebraicGeometry.kernelSubmoduleIso`, `Stacks.AlgebraicGeometry.kernelSubmoduleIso_hom_comp_ι`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
