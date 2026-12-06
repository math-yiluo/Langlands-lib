# Reducing the hyperplane pullback comparison to the integral model

Module `StacksFrontier.AlgebraicGeometry.TwistPullbackChart.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Given a morphism to relative projective space over a fixed base morphism, its component in the integral projective space determines the lift to relative projective space. The relative hyperplane sheaf is the pullback from the integral model, so its further pullback is identified with the pullback along that integral component. Thus `twistPullback_of_atUniverse` derives `Stacks.AmpleImmersionReduction.TwistPullback f` for every f : X ⟶ S from the hypothesis `TwistPullbackAtUniverse`, the proposition that for an invertible M with n + 1 global sections generating its stalks, every g : X ⟶ ℙⁿ_ℤ that restricts on each chart to the morphism given by the section ratios satisfies M ≅ g*𝒪(1). That proposition is defined, not proved, in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/TwistPullbackChart/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
