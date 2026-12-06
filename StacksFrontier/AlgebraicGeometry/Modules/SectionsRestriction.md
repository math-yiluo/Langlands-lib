# Lifting and pulling back global sections

Module `StacksFrontier.AlgebraicGeometry.Modules.SectionsRestriction`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a map φ : M ⟶ N of scheme modules, `exists_sections_eq_of_surjective_app_top` lifts every global section of N when the map on whole-space sections is surjective. A whole-space section determines its compatible restrictions, so one lift there suffices. `epi_of_sections_lift` obtains an epimorphism by lifting a generating family of N: the resulting free-module map to M composes to the epic generator map to N.

For any scheme morphism i : E ⟶ X, `stacksRestrictSections` sends a global section of N to one of i^*N via the adjunction unit N ⟶ i_*i^*N on whole-space sections. `sectionsMap_restrictSections` is naturality with respect to morphisms of modules, by naturality of the unit. `exists_restrictSections_eq` gives a preimage for each section of i^*N when that unit is surjective on whole-space sections; pullback itself does not guarantee this surjectivity.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Modules/SectionsRestriction.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- Renamed, the source's name being declared elsewhere as well (`licenses/Stacks/STX-RENAMES.tsv.md`): `AlgebraicGeometry.Scheme.Modules.restrictSections` is `AlgebraicGeometry.Scheme.Modules.stacksRestrictSections` here.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
