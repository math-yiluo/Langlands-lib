# The local-ring jet quotient and the evaluation target

Module `StacksFrontier.AlgebraicGeometry.ImmersionEvaluationSurjective.JetQuotient`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

A trivialization of M near `x ∈ X` identifies `R = 𝒪_(X, x)` with `M_x` by multiplication by the germ of its basis (`Stacks.StalkJet.stalkEquiv`). A coefficient killing the basis germ vanishes on a smaller trivializing neighbourhood, hence is zero (`eq_zero_of_smul_germ_basis`); and every germ of M at x is a multiple of the basis germ.

This equivalence carries IR to `IM_x` for every ideal I (`map_stalkEquiv_smul_top`), so it induces an R-linear isomorphism `R/𝔪_x² ≃ M_x/𝔪_x²M_x` (`jetQuotient`, `jetEquiv`, `jetEquivEvalQuotient`). For an invertible module over a scheme with a structure morphism to a field k, a local trivialization exists, so the isomorphism exists at every point (`nonempty_jetEquivEvalQuotient`), and it stays linear after restricting scalars to k along `baseGerm`. The two quotients therefore have equal `Module.finrank` over k (`finrank_evalQuotient_eq_finrank_jetQuotient`), without asserting finite-dimensionality.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ImmersionEvaluationSurjective/JetQuotient.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
