# Incidence equations and their restriction to the origin

Module `StacksFrontier.AlgebraicGeometry.GoodNeighbourhood.IncidenceFibre`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `p : X ⟶ Spec k` be a scheme over a field, `L` invertible, and `vⱼ` and `w₀` global sections. On `X ×ₖ 𝔸ᶜₖ`, `incidenceSection` is the section `pr₁* vⱼ − tⱼ · pr₁* w₀` of the pullback of `L`, for the coordinate `tⱼ` pulled back along `pr₂`.

The morphism `originSection` sends `x` to `(x, 0)`, and `isPullback_originSection` identifies `X` with base change of `pr₂` along the rational point `origin`. On this fibre all the coordinates vanish. Consequently `comap_zeroScheme_incidenceSection_originSection` identifies the restriction of each zero scheme with `V(vⱼ)`; `comap_partialIdeal_incidenceSection_originSection` identifies the partial intersections by preservation of suprema under ideal pullback. The zero scheme of the pullback of `w₀` restricts to `V(w₀)` by `comap_zeroScheme_pullback_fst_originSection`. These are equalities of ideal sheaf data, not just of supports.

More generally, for a section `o₀` of `T ⟶ Spec k`, `exists_iso_fromSpecResidueField_of_comp_eq_id` factors it as an isomorphism from `Spec k` to `Spec κ(s)` followed by the residue field point of `T`. The field embedding into `k` is an isomorphism because the base structure supplies its inverse. Separately, `SubschemeSmoothAt.comp_isIso` preserves smoothness of specified relative dimension at a point under composition with a base isomorphism.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/GoodNeighbourhood/IncidenceFibre.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
