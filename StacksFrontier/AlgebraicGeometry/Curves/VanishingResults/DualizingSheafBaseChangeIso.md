# Base change of the dualizing sheaf of a proper curve

Module `StacksFrontier.AlgebraicGeometry.Curves.VanishingResults.DualizingSheafBaseChangeIso`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a field extension `K/k` in the Cohen–Macaulay curve situation, `pullbackDualizingSheafOverFieldIso` identifies the pullback of the canonical dualizing sheaf on `X` with the canonical dualizing sheaf on `X_K`. Neither coherence of the dualizing sheaf nor finiteness of the field extension is assumed. This is the sheaf assertion in part (2) of [Tag 0E32](https://stacks.math.columbia.edu/tag/0E32), not the assertion about the full complex.

The general statement is `isIso_symm_dual_baseChangeTraceForm`: if a quasi-coherent `ω` on `X` carries first-cohomology duality with `dim_k H¹(X, ω) = 1` and a quasi-coherent `ω′` on `X_K` carries the same duality over `K`, the map `g^*ω → ω′` corresponding to the extended trace `t_K` is an isomorphism. `exists_baseFunctional_eq` shows that every functional on `Γ(Spec K)` over `Γ(Spec k)` comes from a `k`-linear functional on `K`, and `dual_comp_symm_dual` that the map pairs every `ψ : F → g^*ω` to `t_K ∘ H¹(ψ)`.

Its kernel vanishes by `eq_zero_of_basePairing_eq_zero`: for each `l : K → k`, `traceAdjunct` (the trace of `l` after the adjunct of `ψ`) pairs on `X` to `l ∘ t_K ∘ H¹(ψ)` (`dual_traceAdjunct_apply`), so it vanishes by the duality on `X`; the traces detect maps into the pushforward, and pushforward along the affine `g` is faithful on quasi-coherent sheaves (the private `eq_zero_of_pushforward_baseChangeProj_map_eq_zero`). For epimorphy, `exists_basePairing_eq_of_isCoherent` realizes every `K`-linear functional on `H¹(X_K, g^*F₀)`, `F₀` coherent on `X`, by the pairing, using first-cohomology base change, the additivity and scalar lemmas `basePairing_add_apply`, `basePairing_zero_apply` and `basePairing_comp_smulEnd_apply`, and `basePairing_pullback_map_pullbackCohomology`. This lifts the adjoints of the finite-type quasi-coherent subobjects of the pushed-forward target, which are coherent and exhaust it, so the cokernel vanishes.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Curves/VanishingResults/DualizingSheafBaseChangeIso.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
