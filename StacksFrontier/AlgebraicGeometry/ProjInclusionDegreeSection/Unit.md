# Functorial pullback of global module sections

Module `StacksFrontier.AlgebraicGeometry.ProjInclusionDegreeSection.Unit`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a morphism of schemes `f : X ⟶ Y` and a sheaf of modules `M` on `Y`, `pullbackSection f M` sends a global section `s` of `M` to its image in the global sections of `f^*M` under the unit of the pullback–pushforward adjunction. `pullback_map_pullbackSection` proves naturality in `M`; `pullbackCongr_hom_pullbackSection` and `pullbackCongr_inv_pullbackSection` show that both directions of `pullbackCongr` for `f = g` carry the section formed with one morphism to the one formed with the other.

`pullbackId_hom_pullbackSection`: `pullbackId` sends the section pulled back along `𝟙` back to `s`. `pullbackComp_inv_pullbackSection`: the inverse of `pullbackComp f g` sends the section pulled back along `f ≫ g` to the section pulled back along `g` and then along `f`; `pullbackComp_hom_pullbackSection` is the forward direction. The identity and the inverse composite case are `CategoryTheory.unit_conjugateEquiv` read on global sections; the forward composite case cancels the isomorphism with `natIso_hom_inv_app`, which cancels a natural isomorphism on sections at a component; the congruence cases are `subst`. The comparisons go through the specified natural isomorphisms, not equalities of pullback objects.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ProjInclusionDegreeSection/Unit.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
