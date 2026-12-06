# Section-ring criteria for properness of relative Proj

Module `StacksFrontier.AlgebraicGeometry.ProjectiveBundle.SectionRings`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`IsGeneratedInDegreeOne` for a graded module algebra at an object of the site requires that, for each n ≥ 0, products of sections in degrees one and n generate the degree n+1 sections as an additive group. Induction on the degree and the direct-sum construction of the section ring show that this condition at U makes the section ring over U generated as an algebra by degree one over degree zero (`adjoin_sectionRingGrading_one_eq_top_of_isGeneratedInDegreeOne`).

`isIso_sectionRingZeroMap` compares the functions on an open U of the base with the degree-zero part of the section ring over U: the comparison is an isomorphism if the scalar-action map r ↦ r·1 onto the sections of the degree-zero piece is bijective. For `finiteType_sectionRing`, a given finite module-generating set for the degree-one sections, together with the degree-one generation condition, gives finite type of the section ring over its degree zero.

`isProper_relativeProjToBase` takes isomorphy of the degree-zero comparison and finite type of the section ring as hypotheses on every affine base open. It applies the properness theorem for the relative Proj chart data with those two inputs.

The module docstring also announces rigidity of homomorphisms out of an algebra generated in degree one, a criterion for the degree-zero bijectivity, and finite type, separatedness, universal closedness and flatness of the structure morphism; these are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ProjectiveBundle/SectionRings.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 17 declarations of the source file 8 are kept. The 9 left out are not needed by the results for which the extract is made: `SheafOfModules.GradedAlgebra.Hom.ext_of_isGeneratedInDegreeOne`, `SheafOfModules.GradedAlgebra.app_natCast_eq_of_isGeneratedInDegreeOne`, `SheafOfModules.GradedAlgebra.apply_eq_of_isGeneratedInDegreeOne`, `Stacks.RelativeProj.Situation.adjoin_range_of_one_eq_top`, `Stacks.RelativeProj.Situation.bijective_smul_one_of_isoUnit`, `Stacks.RelativeProj.Situation.flat_relativeProjToBase`, `Stacks.RelativeProj.Situation.locallyOfFiniteType_relativeProjToBase`, `Stacks.RelativeProj.Situation.range_of_one`, `Stacks.RelativeProj.Situation.universallyClosed_relativeProjToBase`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
