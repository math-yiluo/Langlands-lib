# Annihilation and morphisms to modules killed by an ideal power

Module `StacksFrontier.AlgebraicGeometry.FormalGeometry.CompletionFunctor.Adjunction`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

If IⁿN is the zero subsheaf, `idealPower_smul_sections_eq_bot_of_idealPowerMultiple_eq_bot` shows that I(U)ⁿ kills Γ(N,U) for each affine open U, by the universal property of the ideal-power multiple. For any morphism f : M → N, `comp_eq_zero_of_idealPowerMultiple_eq_bot` then shows that f kills IⁿM: check on affine sections using linearity and pass to the sheaf. Neither result requires quasi-coherence. The adjunction between completion and inverse limit, announced in the module docstring, is not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/FormalGeometry/CompletionFunctor/Adjunction.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 11 declarations of the source file 2 are kept. The 9 left out are not needed by the results for which the extract is made: `Stacks.Algebraization.adicSystemToHom`, `Stacks.Algebraization.adicSystemToHom_π`, `Stacks.Algebraization.coherentObj`, `Stacks.Algebraization.comp_eqToHom_symm_comp_eqToHom`, `Stacks.Algebraization.completionHomLimitEquiv`, `Stacks.Algebraization.completionProjection_homToAdicSystem`, `Stacks.Algebraization.completionProjection_homToAdicSystemApp`, `Stacks.Algebraization.homToAdicSystem`, `Stacks.Algebraization.homToAdicSystemApp`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
