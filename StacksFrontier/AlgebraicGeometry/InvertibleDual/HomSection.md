# Tensoring with the dual of a sheaf

Module `StacksFrontier.AlgebraicGeometry.InvertibleDual.HomSection`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a scheme X and sheaves of 𝒪_X-modules L and L' with L invertible, `Stacks.SheafOfModules.Scheme.tensorDualTwist` is the twist L' ⊗ L^∨: the tensor product `sheafTensor` of L' with the dual `dualSheaf` of L. The isomorphism L' ⊗ L^∨ ≅ SheafHom(L, L') and the identification of the morphisms L ⟶ L' with the global sections of the twist, announced in the module docstring, are not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/InvertibleDual/HomSection.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 7 declarations of the source file 1 are kept. The 6 left out are not needed by the results for which the extract is made: `Stacks.SheafOfModules.Scheme.homTensorDualSectionEquiv`, `Stacks.SheafOfModules.Scheme.tensorDualIsoSheafHom`, `Stacks.SheafOfModules.isIso_tensorDualToSheafHom_of_isInvertible`, `Stacks.SheafOfModules.tensorDualIsoSheafHom`, `Stacks.SheafOfModules.tensorDualIsoSheafHom_hom`, `Stacks.SheafOfModules.valAddEquivOfIso`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
