# Closed immersions of relative Proj charts into projective space

Module `StacksFrontier.AlgebraicGeometry.LocallyProjectiveHProjective.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `A` be a sheaf graded algebra on `S`, `V` an affine open, and `B` the graded section ring of `A` over `V`. Assume the chosen algebra map from the functions on `V` lands in degree zero and agrees with the structure map. If `x₀, …, xₙ` generate `B` as an algebra and belong to degree one, evaluation at the `xⱼ` gives a surjective graded homomorphism from the polynomial ring. `mapDomain_polyGradedHom_eq_top` shows that the induced morphism of projective spectra is defined everywhere; `chartToProjPoly` is this morphism and is a closed immersion (`isClosedImmersion_chartToProjPoly`, the criterion of Tag 01N0). The closed immersion itself needs no agreement with the given structure map. That agreement is used in `zeroHom_polyGradedHom_comp` to identify the degree-zero parts, and so in `chartToProjPoly_projToSpecCoeff`, which makes `chartToProjPoly` a morphism over the spectrum of the functions on `V`.

After identifying the polynomial Proj with relative projective space, `chartToProjectiveSpace` is a closed immersion into `ℙⁿ_V`, with the structure-map identity `chartToProjectiveSpace_over`. If `i : Y ⟶ P.scheme` is a closed immersion over `S` into relative Proj data `P`, `isProjectiveMorphism_pullback_snd` proves that the base change of `Y ⟶ S` to `V` is H-projective: the chart is the base change of `P`, so pulling back `i` and composing with the chart immersion produces the witness.

In `isProjectiveMorphism_pullback_snd_of_degreeOne` the generation hypothesis is decomposed: degree one generates over degree zero, the structure map is onto degree zero, and the chosen finite family spans degree one over the base functions. The lemma `adjoin_eq_top_of_grading_one` is the algebra step; it suffices there that the generated subalgebra contain all of degree one. The conclusions concern only the specified affine open. This is the local half of the implication (1) ⟹ (2) of Stacks Project, Tag 01WB, with the generators left as a hypothesis; no tag is attached to any declaration.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/LocallyProjectiveHProjective/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
