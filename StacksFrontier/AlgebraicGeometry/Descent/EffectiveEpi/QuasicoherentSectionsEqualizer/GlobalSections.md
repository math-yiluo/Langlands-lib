# Composition and scalar compatibility of global section pullback

Module `StacksFrontier.AlgebraicGeometry.Descent.EffectiveEpi.QuasicoherentSectionsEqualizer.GlobalSections`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a scheme morphism `f : X → Y`, `presheafMapTop_id` and `presheafMapTop_apply` identify restriction along `f⁻¹Y = X` with the identity on global sections. `moduleHom_app_restrict` expresses naturality of module maps in opens, and `moduleHom_app_preimage_top` identifies their values over that inverse image with the global map.

`pullbackGlobalSections_unit` computes the pullback of a global section by the unit of the pullback–pushforward adjunction. For `f : X → Y` and `g : Y → Z`, `pullbackGlobalSections_comp` identifies pullback along the composite with successive pullback under the comparison `f^*g^* ≃ (g ∘ f)^*`. The unit composition law and cancellation of the comparison and its inverse on global sections give the formula. `pullbackGlobalSections_smul` gives semilinearity over the map on global functions, since the unit maps into a pushforward whose scalar action is through that ring map. These identities hold for arbitrary module sheaves, without a quasi-coherence or finiteness hypothesis. The equalizer condition on quasi-coherent sections and the affine base-change results announced by the module docstring are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Descent/EffectiveEpi/QuasicoherentSectionsEqualizer/GlobalSections.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 42 declarations of the source file 11 are kept. The 31 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
