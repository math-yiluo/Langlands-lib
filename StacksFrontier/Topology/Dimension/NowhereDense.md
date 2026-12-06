# Nowhere dense closed sets and the dimension of the whole subspace

Module `StacksFrontier.Topology.Dimension.NowhereDense`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a closed subset S of a Noetherian space X, `IsClosed.isNowhereDense_iff_forall_irreducibleComponents_not_subset` says S is nowhere dense exactly when it contains no irreducible component. Every component contains a nonempty open of X, so a component inside S gives nonempty interior. Conversely, a component through an interior point meets the interior in a dense open of that component and hence lies in S.

`topologicalKrullDim_univ` identifies the dimension of the entire space viewed as a subspace with the dimension of X, by the canonical homeomorphism. This last identity does not require Noetherianity.

The module docstring announces that a nowhere dense closed subset of a Noetherian space has strictly smaller dimension; the file holds none of its dimension inequalities.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Dimension/NowhereDense.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 13 declarations of the source file 3 are kept. The 10 left out are not needed by the results for which the extract is made: `IsNowhereDense.exists_natCast_topologicalKrullDim_lt`, `IsNowhereDense.not_isMax_of_subset`, `IsNowhereDense.toNat_unbotD_topologicalKrullDim_lt`, `IsNowhereDense.topologicalKrullDim_add_one_le`, `IsNowhereDense.topologicalKrullDim_le_of_le_natCast_succ`, `IsNowhereDense.topologicalKrullDim_lt`, `IsNowhereDense.topologicalKrullDim_nonpos_of_le_one`, `exists_natCast_of_ne_bot_of_ne_top`, `isNowhereDense_preimage_val_iff_forall_irreducibleComponents`, `toNat_unbotD_topologicalKrullDim_lt_of_isNowhereDense_subspace`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
