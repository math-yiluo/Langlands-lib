# Source naturality of Proj maps built from global sections

Module `StacksFrontier.AlgebraicGeometry.ProjectiveSpaceSections.FromGlobalSections`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let A be a nonnegatively graded ring and let f : A → Γ(X,𝒪_X) carry the irrelevant ideal to the unit ideal. For a scheme morphism g : Y → X, the pullback homomorphism Γ(g)∘f again carries this ideal to the unit ideal (`stacks_map_irrelevant_comp_appTop_eq_top`). `stacks_comp_fromOfGlobalSections`, which takes that fact as a hypothesis, proves that the morphism to Proj constructed from the pullback homomorphism is the composite of g with the morphism constructed from f.

On a basic open where the value of a positive-degree homogeneous element is inverted, the proof uses the naturality of the map to the spectrum of the localized global-section ring (`resLE_comp_toSpecΓ_restrict_basicOpenIsoSpecAway_hom`, with the auxiliary identities `homOfLE_toSpecΓ_restrict_ι` and `homOfLE_toSpecΓ_restrict_basicOpenIsoSpecAway_hom_SpecMap`). `resLE_comp_toBasicOpenOfGlobalSections` then identifies the pulled-back chart map. `basicOpen_ι_comp_fromOfGlobalSections` describes the morphism on each such basic open as the chart map followed by the inclusion of D₊(r), and the equalities on these charts give the global equality.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ProjectiveSpaceSections/FromGlobalSections.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- Renamed, the source's name being declared elsewhere as well (`licenses/Stacks/STX-RENAMES.tsv.md`): `AlgebraicGeometry.Proj.comp_fromOfGlobalSections` is `AlgebraicGeometry.Proj.stacks_comp_fromOfGlobalSections` here; `AlgebraicGeometry.Proj.map_irrelevant_comp_appTop_eq_top` is `AlgebraicGeometry.Proj.stacks_map_irrelevant_comp_appTop_eq_top` here.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
