# Dimension of the local ring at a non-generic point

Module `StacksFrontier.AlgebraicGeometry.LocalCohomology.CoherentPushforwardCriterion`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For an integral scheme Z and a point w distinct from its generic point, `Stacks.LocalCohomology.one_le_ringKrullDim_stalk_of_ne_genericPoint` gives dim 𝒪_{Z,w} ≥ 1. The generic point specializes strictly to w, so the coheight of w in the specialization order is at least one. The stalk dimension is that coheight (Stacks Project, Tag 02IZ). No Noetherianity or completion is involved. The module docstring also announces depth estimates, dimension bounds for the associated components of the completed local ring, and a criterion for a point outside an open subscheme not to be generic; these are not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/LocalCohomology/CoherentPushforwardCriterion.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 8 declarations of the source file 1 are kept. The 7 left out are not needed by the results for which the extract is made: `Stacks.LocalCohomology.ne_genericPoint_of_notMem_range`, `Stacks.LocalCohomology.one_le_depth_of_isSMulRegular`, `Stacks.LocalCohomology.one_le_depth_of_maximalIdeal_ne_bot`, `Stacks.LocalCohomology.one_le_ringKrullDim_quotient_adicCompletion`, `Stacks.LocalCohomology.one_le_ringKrullDim_quotient_adicCompletion_stalk`, `Stacks.LocalCohomology.ringKrullDim_quotient_adicCompletion_stalk_eq_one`, `Stacks.LocalCohomology.ringKrullDim_quotient_adicCompletion_stalk_eq_one_of_notMem_range`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
