# Restriction morphisms for pushforwards from opens

Module `StacksFrontier.AlgebraicGeometry.RelativeMayerVietoris.Restriction`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`pushRestrict F W` is the restriction of a scheme module F to an open W followed by pushforward along its inclusion. For W′⊆W, `resPush` maps these objects by restriction: over an open T it is the ordinary section restriction from W∩T to W′∩T (`resPush_app`). The required open identity `ι_image_preimage` is that the image of the inverse image of T under the inclusion of W is W∩T. These maps compose according to successive restriction (`resPush_comp`).

The two-open versions of the sheaf condition give uniqueness of a section from its restrictions (`eq_of_res_eq₂`) and existence of a gluing when the two sections agree on the overlap (`exists_gluing₂`). The file also shows that monomorphisms of scheme modules induce injective maps on sections (`injective_app_of_mono`). These are the section-level inputs for the Mayer–Vietoris kernel calculation.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/RelativeMayerVietoris/Restriction.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
