# Field extension on cohomology and the duality trace

Module `StacksFrontier.AlgebraicGeometry.Curves.VanishingResults.DualizingSheafBaseChange`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

In the Cohen–Macaulay curve situation, let `K/k` be a field extension and `g : X_K → X` its projection. `isPullback_baseChange` records the cartesian square over `Spec K → Spec k` (`baseChangeBase`); the base ring map is flat and `Γ(Spec K)` is free over `Γ(Spec k)` (`flat_baseChangeBase_appLE`, `free_baseChangeBase`), and `g` is affine (`isAffineHom_baseChangeProj`). Sections of a quasi-coherent sheaf over every open commute with the extension (`bijective_sectionsBaseChangeMap_baseChange`), so each `k`-linear functional on `K` gives a trace `baseChangeTrace : g_* g^* F → F`, and `twistedUnit_comp_baseChangeTrace` says the twisted unit followed by it is multiplication by the value of the functional.

For a quasi-coherent `F`, `pullbackCohomology` is the pullback map `Hⁿ(X, F) → Hⁿ(X_K, g^*F)`, semilinear along `k → K` (`pullbackCohomology_smul`), and `cohomologyBaseChange` takes `a ⊗ x` to `a · g^*x` (`cohomologyBaseChange_tmul`). `traceCohomology` is the trace of `l : K → k` on cohomology; `traceCohomology_cohomologyBaseChange` shows that it recovers `l ⊗ Hⁿ(X, F)` on the tensor product, which gives `cohomologyBaseChange_injective`. A dimension comparison gives bijectivity when both spaces are finite-dimensional; `cohomologyBaseChange_bijective` covers coherent `F` (whose pullback is coherent by `isCoherent_pullback_baseChangeProj`), and `cohomologyBaseChange_bijective_of_finrank_pos` deduces finiteness of the target from finite positive dimension of the source. The naturality section proves naturality of the pullback map on cohomology and that multiplication by `a ∈ K` acts on cohomology as `a`.

For a quasi-coherent `ω` with first-cohomology duality and `dim H¹(X, ω) = 1`, `traceForm` is the functional `t` corresponding to the identity, and `dual_eq_traceForm_comp` says the duality pairs `u : F → ω` with `t ∘ H¹(u)`. By `cohomologyBaseChange_bijective_one` the base change map is bijective on `H¹(X, ω)`, which transports `K ⊗ t` to `baseChangeTraceForm` on `H¹(X_K, g^*ω)`; it restricts to `t` on pulled-back classes, and `traceForm_traceCohomology` says `t` after the trace of `l` equals `l` after the new trace. `basePairing` pairs a map `ψ : F → g^*ω` on `X_K` with it. This builds the comparison for the base-change statement of [Tag 0E32](https://stacks.math.columbia.edu/tag/0E32), not the isomorphism of dualizing sheaves itself.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Curves/VanishingResults/DualizingSheafBaseChange.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 40 declarations of the source file 38 are kept. The 2 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.CohenMacaulayCurveSituation.pullbackCohomology_apply`, `AlgebraicGeometry.CohenMacaulayCurveSituation.traceCohomology_apply`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
