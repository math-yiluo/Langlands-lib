# Cohomology vanishing above the fiber dimension over an affine base

Module `StacksFrontier.AlgebraicGeometry.TopDegreeBaseChange.AffineBaseVanishing`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a proper map `f : X ⟶ Y` with `Y` affine and every fiber of dimension at most `d`, `isZero_rightDerivedPlus_of_forall_fiber_dim_le_of_affineBase` shows that the cohomology Hⁱ(X,F) of a quasi-coherent module F vanishes for i > d. The result does not require Y to be Noetherian or the original map to be of finite presentation.

For a finitely presented map (`isZero_rightDerivedPlus_of_forall_fiber_dim_le_of_finitePresentation`), approximation over a cofiltered affine system (`exists_isProper_isLocallyNoetherian_model`, the case of `exists_isProper_isLocallyNoetherian_model_of_isLimit` for the spectra of the finitely generated subalgebras of `Γ(Y, ⊤)`) gives an affine morphism `a : X ⟶ T` and a proper finite-stage model `g : T ⟶ S` over a locally Noetherian affine base with the same fiber dimension bound. Properness and the fibre bound are recovered at later stages by `exists_isProper_pullback_snd` (Tag 081F) and `exists_stage_fiber_dim_le` (Tag 05M5, applied to the base changes of one morphism indexed by `Over i`, with `baseChangeProjection`, `baseChangeProjection_isPullback`, `isPullback_stage_lift` and `topologicalKrullDim_fiber_eq_of_over_iso` as helpers). Affine pushforward identifies the relevant cohomology with that of `a_* F` on the model (`isZero_rightDerivedPlus_of_isZero_pushforward`, Tag 089W, using `isZero_of_isZero_restrictScalars`), and the vanishing over the Noetherian base is `FibreDimension.isZero_rightDerivedPlus_moduleGlobalSections_of_affine_base_of_isQuasicoherent` from another file. The general case uses `exists_isClosedImmersion_isProper_finitePresentation_fiber_dim_le` (Tags 09ZR and 05M5) to embed X as a closed subscheme of a proper finitely presented model over Y satisfying the dimension bound, then again uses quasi-coherence and cohomology comparison for affine pushforward.

The model of `exists_isProper_isLocallyNoetherian_model` is stated with no equation relating `a` and `g` to `f`; the proof needs only an affine morphism out of `X` and a bounded proper morphism onto a Noetherian affine base. The module docstring also lists a restatement for every proper morphism onto an affine scheme, which is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/TopDegreeBaseChange/AffineBaseVanishing.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 15 declarations of the source file 14 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.AlgebraicGeometry.TopDegreeBaseChange.cohomology_vanishing_of_forall_topologicalKrullDim_fiber_le`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
