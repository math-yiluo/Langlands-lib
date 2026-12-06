# Spanning germs and generation by global sections

Module `StacksFrontier.AlgebraicGeometry.StalkwiseGeneration.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

In `Stacks.StalkwiseGeneration`, `exists_stalk_smul_eq` rewrites the action of a coefficient in the ring-sheaf stalk as the action of a coefficient in `𝒪_{X,x}`, by representing the coefficient and module element on a common open. `maximalSmulRing` expresses `𝔪_xM_x` as a submodule for the ring-sheaf stalk action; `mem_of_Γgerm_smul` gives closure under germs of multiples by global functions.

For invertible M, if the germs of a family of global sections span `M_x`, some member is nonvanishing at x (`exists_mem_nvOpen_of_span_eq_top`). Otherwise all germs, and hence their span, would lie in the proper maximal-ideal multiple. More generally, a family spanning all stalks gives `GeneratesStalks` by converting each finite sum's coefficients (`generatesStalks_of_span_eq_top`), with no invertibility or finiteness hypothesis. Under `Stacks.AmpleEventualGeneration.IsFinGen` for M one obtains a finite global generating family by taking the top open, and therefore obtains a stalk-generating family indexed by `Fin (m + 1)` (`exists_generatesStalks_of_isFinGen`); pad by a zero section to allow the original family to be empty. The module docstring also lists an equivalence form, whose converse direction is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/StalkwiseGeneration/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 8 declarations of the source file 7 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.StalkwiseGeneration.generatesStalks_iff_span_eq_top`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
