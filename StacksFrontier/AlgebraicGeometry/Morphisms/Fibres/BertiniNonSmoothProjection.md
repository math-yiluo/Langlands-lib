# Structure map of the universal divisor

Module `StacksFrontier.AlgebraicGeometry.Morphisms.Fibres.BertiniNonSmoothProjection`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let D be a `FamilyDivisors` datum over k, with ambient scheme X, parameter affine space `𝔸^r_k`, and universal divisor `H_univ ⊆ 𝔸^r_X`. `Stacks.Bertini.FamilyDivisors.universalDivisorToBase` is the composite of the divisor inclusion, the projection to X, and the structure map of X. If `X → Spec k` is locally of finite type, `locallyOfFiniteType_universalDivisorToBase` gives the same property for this composite, using the closed immersion and the finite-dimensional affine-space projection. `universalFamilyMap_comp_over` identifies the composite `H_univ → 𝔸^r_k → Spec k` with the structure map by the base compatibility of the map on affine space. The module docstring announces the projection of the non-smooth locus to X and a smoothness criterion from a bound on its fibres; the file does not contain them.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Morphisms/Fibres/BertiniNonSmoothProjection.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 7 declarations of the source file 3 are kept. The 4 left out are not needed by the results for which the extract is made: `Stacks.Bertini.FamilyDivisors.exists_nonempty_opens_subset_smoothLocus_of_fiber_le`, `Stacks.Bertini.FamilyDivisors.nonSmoothToX`, `Stacks.Bertini.FamilyDivisors.nonSmoothToX_comp_toBase`, `Stacks.Bertini.FamilyDivisors.smooth_specializedDivisor_forGeneral_of_fiber_le`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
