# Homogeneous Rees sections and the ideal-power action

Module `StacksFrontier.AlgebraicGeometry.FormalFunctions.CohomologyReesSystemGraded`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

On a ringed site, `smulSectionsHom` sends a global algebra section of degree `i` to multiplication `Mₙ ⟶ Mₙ₊ᵢ` on a graded module. On each object the map multiplies by the restriction of that section, so compatibility with restriction follows from naturality of the action.

Let `I ⊆ A` and `X → Spec A`, with `ℐ = I·𝒪_X`. For `a ∈ Iᵏ`, `baseReesLift` lifts its scalar map from `𝒪_X` to the subsheaf `ℐᵏ`; `baseReesSection` evaluates the lift at `1`. The lift exists because the scalar vanishes in the quotient, checked on an affine cover. `reesPieceAmbient_baseReesSection` identifies the ambient section with the pullback of `a`; checking there gives the addition and unit identities and the ambient multiplication formula `reesPieceAmbient_reesMultiplication_baseReesSection`.

For a module `F` and `n ≥ 0`, `reesMultiple_natCast_eq_idealPowerSub` identifies its degree-`n` Rees piece with `ℐⁿF`. `smulSectionsHom_reesGradedModule_coe` and `idealPowerSmul_coe` compute both scalar actions in `F` as multiplication by the same restricted function. `submoduleCast` transports across equal subsheaves without changing the ambient section. The `A`-linearity of the attached section and the identification of the action on `⨁ₙ ℐⁿF` with `idealPowerSmul` up to these transports, announced in the module docstring, are not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/FormalFunctions/CohomologyReesSystemGraded.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 27 declarations of the source file 23 are kept. The 4 left out are not needed by the results for which the extract is made: `Stacks.Cohomology.FormalFunctions.eval_baseReesSection_smul`, `Stacks.Cohomology.FormalFunctions.reesMultiple_add_eq_idealPowerSub`, `Stacks.Cohomology.FormalFunctions.smulSectionsHom_reesGradedModule_eq`, `Stacks.Cohomology.FormalFunctions.submoduleCast_comp_ι`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
