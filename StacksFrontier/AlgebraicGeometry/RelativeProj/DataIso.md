# Invariance of relative Proj under isomorphisms of its chart data

Module `StacksFrontier.AlgebraicGeometry.RelativeProj.DataIso`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`Data.Iso` records mutually inverse graded ring maps on each affine base open compatible with restriction and with the degree-zero maps from the base. They give isomorphisms `projIso` of the absolute Proj charts, the forward morphism being `Proj.map` of the inverse graded ring map; the irrelevant-ideal hypothesis of `Proj.map` holds for a map with a right inverse (`irrelevant_le_map_of_comp_eq_id`). The chart isomorphisms lie over the base (`projIso_hom_chartToOpen`).

The chart isomorphisms respect transitions (`map_projIso_hom`), so they give an isomorphism `natIso` of the two diagrams. Passing to colimits constructs `relativeProjIso`. It commutes with all chart inclusions (`chartι_relativeProjIso_hom`) and with the two structure morphisms to the base (`relativeProjIso_hom_toBase`).

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/RelativeProj/DataIso.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
