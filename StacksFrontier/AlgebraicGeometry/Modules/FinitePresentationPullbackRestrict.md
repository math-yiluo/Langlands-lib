# Finite presentation over inverse images of opens

Module `StacksFrontier.AlgebraicGeometry.Modules.FinitePresentationPullbackRestrict`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For g : Y → X and an open U of X, `Stacks.Modules.isFinitePresentation_pullback_on_preimage` shows that g*F is finitely presented over g⁻¹(U) if F is finitely presented over U. The two restrictions are related by pullback along the restricted morphism, which preserves finite presentation.

For f : X → S, an open U ⊂ S and a map G → F with G of finite type, `Stacks.Modules.isFinitePresentation_pullback_cokernel` gives finite presentation of the cokernel over f⁻¹(U) if F is finitely presented there. Pullback to that open preserves finite type and cokernels, so the finite-presentation criterion for the cokernel applies.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Modules/FinitePresentationPullbackRestrict.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
