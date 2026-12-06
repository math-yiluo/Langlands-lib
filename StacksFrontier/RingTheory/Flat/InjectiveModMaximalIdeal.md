# Flat cokernels from injectivity on the closed fibre

Module `StacksFrontier.RingTheory.Flat.InjectiveModMaximalIdeal`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `R → S` be a local homomorphism of local rings, essentially of finite presentation, and let `u : M → N` be a map of `S`-modules with `M` finite and `N` finitely presented over `S`, and with `N` flat over `R`. If the map `M/𝔪M → N/𝔪N` induced by `u` modulo the maximal ideal 𝔪 of `R` is injective, `Module.Flat.flat_quotient_range_of_injective_mapQ_maximalIdeal` gives flatness of the cokernel `N/u(M)` over `R`. The proof shows u(M) ∩ 𝔪N = 𝔪u(M), deduces from flatness of `N` that 𝔪 ⊗ (N/u(M)) → N/u(M) is injective, and applies the local criterion for essentially finitely presented algebras ([Stacks 046Y](https://stacks.math.columbia.edu/tag/046Y)).

Separately, `CategoryTheory.isLocalHom_map_of_isLocalHom_app` shows that the transition maps of a preorder-indexed diagram of commutative rings are local if every component of a natural transformation from it to a constant ring is local.

The module docstring also announces injectivity of `u` when its kernel is finite over `S`; the file does not hold that result.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Flat/InjectiveModMaximalIdeal.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 17 declarations of the source file 12 are kept. The 5 left out are not needed by the results for which the extract is made: `Module.Flat.exact_restrictScalars_mkQ`, `Module.Flat.injective_and_flat_quotient_range_of_fg_ker_of_injective_mapQ_maximalIdeal`, `Module.Flat.injective_of_fg_ker_of_injective_mapQ_maximalIdeal`, `Module.Flat.ker_le_smul_ker`, `Module.Flat.smul_le_restrictScalars_maximalIdeal_smul`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- The one reference to EGA or SGA that the source writes as an attribute of that library belongs to a declaration left out.
