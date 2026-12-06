# Comparing the module categories on corresponding nested opens

Module `StacksFrontier.AlgebraicGeometry.PseudoCoherent.RestrictRestrict`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

An open V of the open subspace X|U of a ringed space corresponds to an ambient open W ⊆ U. `CorrespondingOpens` records the two opens, with W ⊆ U and a point of U lying in V exactly when it lies in W; `ofSub` builds it from V and `ofBase` from W. The maps `homToBase` and `homToSub` between the carriers of (X|U)|V and X|W are the identity on points of X and are mutually inverse by definition.

The resulting equivalence of sites of opens, `sitesEquiv`, is continuous in both directions. The file compares their structure sheaves (`structureSheafCompare`, `structureSheafCompare'`) by checking the images of the pulled-back opens (`image_eq_base`) and the corresponding restriction maps, with compatible unit and counit identities. `compareEquiv` therefore identifies the two categories of module sheaves. Its comparison functor `compare` is additive and preserves finite limits and colimits. The module docstring also lists lemmas computing the sections of the comparison functor, which are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/PseudoCoherent/RestrictRestrict.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 46 declarations of the source file 41 are kept. The 5 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.RingedSpace.CorrespondingOpens.compareEquiv_functor`, `AlgebraicGeometry.RingedSpace.CorrespondingOpens.compare_map_val_app_apply`, `AlgebraicGeometry.RingedSpace.CorrespondingOpens.compare_obj_val_map_forget`, `AlgebraicGeometry.RingedSpace.CorrespondingOpens.compare_obj_val_obj`, `AlgebraicGeometry.RingedSpace.isContinuous_isOpenEmbedding_functor`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- The one reference to EGA or SGA that the source writes as an attribute of that library belongs to a declaration left out.
