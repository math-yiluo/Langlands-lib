# Unit rescaling of a Proj map from global sections

Module `StacksFrontier.AlgebraicGeometry.ProjectiveSpaceSections.UnitRescale`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let f and f′ map a nonnegatively graded ring A to Γ(X,𝒪_X). Assume both carry the irrelevant ideal to the unit ideal and that for each homogeneous a of degree d one has f′(a)=uᵈf(a) for a fixed unit u. `fromOfGlobalSections_congr_unit` proves equality of the resulting morphisms to Proj A.

Multiplying by a unit leaves a basic open unchanged (`basicOpen_unit_mul`), and the canonical morphism from a basic open to the spectrum of the localized global sections changes only by the identification of the two localizations (`isoOfEq_hom_comp_toSpecΓ_restrict_basicOpenIsoSpecAway_hom`). That identification sends the two evaluations of a degree-zero fraction to the same element, since the powers of u in its numerator and denominator cancel (`Away_lift_comp_map_comp_algebraMap`). Thus the standard-chart morphisms agree after identifying their domains (`isoOfEq_hom_comp_toBasicOpenOfGlobalSections`), and those domains cover X.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ProjectiveSpaceSections/UnitRescale.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
