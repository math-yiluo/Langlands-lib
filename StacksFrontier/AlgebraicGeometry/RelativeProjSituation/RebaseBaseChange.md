# Rebasing module base change across a pushout

Module `StacksFrontier.AlgebraicGeometry.RelativeProjSituation.RebaseBaseChange`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `R, S, C, D` be commutative rings with compatible algebra structures making D the pushout of `S ← R → C`. Let M be a C-module and N a D-module with the indicated compatible scalar towers. If a C-linear map `f : M → N` induces an isomorphism `S ⊗_R M → N` by extension of scalars from R, then `isBaseChange_of_isPushout` shows that it also induces an isomorphism `D ⊗_C M → N`.

On pure tensors the latter map agrees with cancellation of iterated base change `D ⊗_C M ≅ S ⊗_R M` followed by the given isomorphism. Additivity extends the agreement to the whole tensor product, and the map sends `1 ⊗ m` to `f(m)`. Neither flatness nor a freeness assumption is required.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/RelativeProjSituation/RebaseBaseChange.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
