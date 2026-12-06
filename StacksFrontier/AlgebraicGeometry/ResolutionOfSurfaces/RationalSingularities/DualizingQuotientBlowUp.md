# Dualizing quotients on a maximal-ideal blowup

Module `StacksFrontier.AlgebraicGeometry.ResolutionOfSurfaces.RationalSingularities.DualizingQuotientBlowUp`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`exists_surjective_tensor_stalk_of_epi` turns an epimorphism `f^*M̃ ⟶ F`, for a morphism `f : X ⟶ Spec R`, into a surjection `𝒪_{X,x} ⊗_R M ⟶ F_x` at every point `x`, by the pullback-stalk formula and surjectivity of stalk maps of epimorphisms. `Stacks.Duality.IsDualizingModule.isDualizingRingModule_stalk`: on a locally Noetherian scheme, the stalk of a dualizing module is a dualizing module of the local ring.

`dualizingQuotientAt_rationalSingularitySituationBlowUp`: for `A` not regular and a dualizing module `ω` of `A` such that the relative dualizing complex of `ω` on the blowup `f : X ⟶ Spec A` is a dualizing complex, every point `z` of `X` satisfies `DualizingQuotientAt`: some dualizing module of `𝒪_{X,z}` is a quotient of `𝒪_{X,z} ⊗_A ω`. The proof takes the dualizing module `ω_X` normalized relative to `ω` and the epimorphism `f^*ω ⟶ ω_X`, and applies the two lemmas above. `dualizingQuotientAt_blowUp_maximalIdealSheaf_of_isDualizingComplex` expresses the result for the blowup of `Spec A` in `maximalIdealSheaf A`, for `A` a two-dimensional Noetherian normal local Nagata domain defining a rational singularity, assumed not regular, given a dualizing module, a locally Noetherian blowup and the hypothesis `hE1` that the relative dualizing complex is dualizing for every rational singularity situation and every dualizing module. The result is a surjection onto a dualizing module, not an isomorphism.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ResolutionOfSurfaces/RationalSingularities/DualizingQuotientBlowUp.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
