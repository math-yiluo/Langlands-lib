# Restriction on the target before pulling back sections

Module `StacksFrontier.AlgebraicGeometry.ModuleLimits.LocalDescentGlue`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `f : Y ⟶ X` be a morphism of schemes and M an `𝒪_X`-module. `pullback_pushforward_val_map` identifies restriction in `f_*f^*M` with restriction of `f^*M` along the inverse images of the opens (by `rfl`). For `U′ ⊆ U` in X and a fixed open `W ⊆ f⁻¹U′` in Y, `pullbackSection_target_le` says that pulling back `s|_U′` to W gives the same section as pulling back `s ∈ Γ(U, M)` directly to W, the pulled-back section being `Scheme.Modules.stacksPullbackSection`. This follows from naturality of the adjunction unit and composition of restrictions. The comparison holds for arbitrary M and does not assume `W = f⁻¹U′`.

The module docstring announces the local descent data for Tag 01ZR (2) and their glueing; the file holds none of these results, and the variables of its later sections are unused.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ModuleLimits/LocalDescentGlue.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 11 declarations of the source file 2 are kept. The 9 left out are not needed by the results for which the extract is made: `Stacks.AlgebraicGeometry.ModuleLimits.exists_canonical_eq_of_cover`, `Stacks.AlgebraicGeometry.ModuleLimits.image_resLE_preimage_le`, `Stacks.AlgebraicGeometry.ModuleLimits.localDescent_of_resLE_canonical_eq`, `Stacks.AlgebraicGeometry.ModuleLimits.map_resLE_eq_of_localDescent`, `Stacks.AlgebraicGeometry.ModuleLimits.map_resLE_val_app_doublePullbackSection`, `Stacks.AlgebraicGeometry.ModuleLimits.restrictPullbackObjIso_hom_pullbackSection'`, `Stacks.AlgebraicGeometry.ModuleLimits.restrictPullbackObjIso_inv_pullbackSection'`, `Stacks.AlgebraicGeometry.ModuleLimits.restrictTo_pullbackRestrictHom`, `Stacks.AlgebraicGeometry.ModuleLimits.valSections_image`.
- 4 commands that are not declarations are left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
