# Homogeneous pieces of the graded section ring

Module `StacksFrontier.AlgebraicGeometry.RelativeProjBridge.SectionComponent`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let A be a sheaf graded algebra on S, `U ⊆ S` open, and `n ∈ ℕ`. In `Stacks.AlgebraicGeometry.RelativeProjBridge.SheafGradedAlgebra`, `ofGrading` includes the homogeneous sections `A_n(U)` into the degree-n subgroup of the graded section ring. `componentEquiv` is the inverse additive equivalence, taking the n-th component. The identities use `of_component` and the projection formula for the n-th direct-sum inclusion.

`gradeZeroHom` corestricts the ring map from `𝒪_S(U)` to the degree-zero subring; `coe_gradeZeroHom` identifies its composite with the inclusion as the original structure map. The module docstring also announces that multiplication by this degree-zero image of `r` is the module action of `r` on homogeneous sections; that result is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/RelativeProjBridge/SectionComponent.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 9 declarations of the source file 8 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.AlgebraicGeometry.RelativeProjBridge.SheafGradedAlgebra.coe_ofGrading_smul`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
