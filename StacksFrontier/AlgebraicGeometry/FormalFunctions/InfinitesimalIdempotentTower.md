# Lifting fibre idempotents through infinitesimal neighbourhoods

Module `StacksFrontier.AlgebraicGeometry.FormalFunctions.InfinitesimalIdempotentTower`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

A disjoint open cover `U ∐ V = X` gives a global idempotent by gluing 1 on U and 0 on V (`exists_isIdempotentElem_res_eq_one_res_eq_zero`). Conversely, an idempotent e gives the disjoint basic opens `D(e)` and `D(1 − e)`, on which its restrictions are 1 and 0. Therefore `exists_isIdempotentElem_appTop_eq_of_isHomeomorph` lifts an idempotent across a morphism inducing a homeomorphism by transporting the open partition.

For any `f : X → Y` and `y ∈ Y`, the positive-order infinitesimal neighbourhoods have the same image in X as the fibre and their transitions induce homeomorphisms. Thus `infinitesimalIdempotent` lifts an idempotent of the fibre to compatible idempotents in all positive orders, using the order-one fibre identification and successive lifts. The identities `infinitesimalIdempotent_restrict` and `infinitesimalIdempotent_zero` specify compatibility and the initial value: index 0 of `infinitesimalIdempotent` is the idempotent on the order-one neighbourhood, not on the order-zero neighbourhood. This is a tower construction, not an extension to an open of X.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/FormalFunctions/InfinitesimalIdempotentTower.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 18 declarations of the source file 17 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.FormalFunctions.infinitesimalIdempotent_isIdempotentElem`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
