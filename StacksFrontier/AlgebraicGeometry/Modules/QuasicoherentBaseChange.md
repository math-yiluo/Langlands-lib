# Base change of quasi-coherent sections on affine opens

Module `StacksFrontier.AlgebraicGeometry.Modules.QuasicoherentBaseChange`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For U ⊆ V opens of X, `algebraOfLE` and `moduleOfLE` use restriction of functions to give the scalar actions, and `restrictₗ` is linear over Γ(V, 𝒪_X). If M is quasi-coherent, V affine and U = D(a), `isLocalizedModule_restrictₗ` identifies the restriction as localization away from a. The proof applies the affine spectrum formula and transports along the chart's linear section equivalences. Separately, `basicOpenSectionMap` is the restriction Γ(V, M) ⟶ Γ(D(r), M), for any module and any open V, as a Γ(V, 𝒪_X)-linear map.

For arbitrary nested affine opens U ⊆ V, `isBaseChange_restrictₗ` proves that the comparison map

Γ(U, 𝒪_X) ⊗_{Γ(V, 𝒪_X)} Γ(V, M) ⟶ Γ(U, M)

is an isomorphism. The basic opens D(a), for a ∈ Γ(V, 𝒪_X), that lie in U cover U, and on each of them the localization formula applies over both U and V. The algebraic criterion `isBaseChange_of_span` tests this comparison by localizing at elements generating the unit ideal of the target ring. The arbitrary-open restriction map is defined without affineness, but the base-change conclusion assumes both opens are affine.

The resulting linear equivalence from the tensor product, which the module docstring lists among the main definitions, is not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Modules/QuasicoherentBaseChange.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 18 declarations of the source file 16 are kept. The 2 left out are not needed by the results for which the extract is made: `Stacks.AlgebraicGeometry.QuasicoherentBaseChange.baseChangeEquiv`, `Stacks.AlgebraicGeometry.QuasicoherentBaseChange.baseChangeEquiv_one_tmul`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
