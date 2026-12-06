# Comparing degree-one Rees generators and their charts

Module `StacksFrontier.AlgebraicGeometry.Blowup.ReesDegreeOneComparison`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

On an affine open `U`, the comparison `reesSectionGradedHom` between the Rees section ring and the ordinary Rees algebra sends the degree-one element `reesDegreeOne I U a` of `a ∈ I(U)` to the monomial a·t (`coe_reesSectionGradedHom_reesDegreeOne`), that is, to `Stacks.Blowup.reesDegOne` (`reesSectionGradedHom_reesDegreeOne`). The comparison is injective (`injective_reesSectionGradedHom`) and compatible with restriction. It follows that restriction sends a degree-one generator to the degree-one generator of the restricted section (`gradedSectionRestriction_reesDegreeOne`); the preimage of its standard open under the chart transition is therefore the standard open of that restricted generator (`projInclusionMap_preimage_basicOpen_reesDegreeOne`).

For two sections `a, a'`, multiplying the degree-one generator of either by the degree-zero image of the other gives the same result, since both map to a·a'·t (`sectionRingBaseMap_mul_reesDegreeOne_comm`). This identity serves the comparisons on overlapping charts; it is not a global trivialization.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Blowup/ReesDegreeOneComparison.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
