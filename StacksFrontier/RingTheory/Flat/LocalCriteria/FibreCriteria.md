# Lifting algebraic properties from a closed fibre

Module `StacksFrontier.RingTheory.Flat.LocalCriteria.FibreCriteria`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

These criteria lift injectivity, nonzerodivisors, regular sequences, exactness at one place of a complex, and freeness across a local homomorphism R → S of commutative local rings with S Noetherian. Write 𝔪 for the maximal ideal of R.

- `Module.Flat.injective_and_flat_quotient_range_of_injective_mapQ_maximalIdeal_of_isNoetherianRing` gives injectivity and an R-flat cokernel for an R-linear u : N → M with N finite over S and M flat over R, provided N/𝔪N → M/𝔪M is injective.
- `Module.Flat.mem_nonZeroDivisors_and_flat_quotient_span_singleton_of_mem_nonZeroDivisors_maximalIdeal`: if moreover R is Noetherian and S is flat over R, an element f of S whose image in S/𝔪S is a nonzerodivisor is a nonzerodivisor of S, and S/fS is R-flat.
- `Module.Flat.isRegular_and_flat_quotient_ofList_take_of_isRegular_maximalIdeal`: under the same hypotheses, a list f₁, …, f_c of elements of S whose images form a regular sequence in S/𝔪S is a regular sequence in S, and every S/(f₁, …, f_i) is R-flat.
- `Module.Flat.ker_eq_range_and_flat_quotient_range_of_mem_sup_smul_top` applies the first criterion at one index of a complex P → N → M of S-modules, g followed by f with f ∘ g = 0, N finite over S and M flat over R. If f(x) ∈ 𝔪M forces x ∈ 𝔪N + g(P), then Ker f = Im g and M/f(N) is R-flat.
- `Module.Flat.free_and_flat_of_free_maximalIdeal` takes a finite nonzero S-module M flat over R, and assumes R Noetherian as well. If M/𝔪M is free over S/𝔪S, then M is free over S and S is flat over R.

Public helper lemmas: `Stacks.Flatness.FibreNonZeroDivisor.mapQ_injective_iff` says that the map M/p → N/q induced by g is injective exactly when g⁻¹(q) ⊆ p; `Module.Flat.injective_mapQ_restrictScalars_of_forall_mem` uses it to test injectivity of the map of R-fibres N/IN → M/IM of an S-linear map on the submodules (IS)N and (IS)M; `Module.Flat.quotient_of_eq_bot` passes R-flatness to the quotient by a zero submodule; `Stacks.Flatness.RegularSequenceQuotient.isRegular_ringEquiv_congr` transports regular sequences along a ring isomorphism.

The first criterion uses estimates modulo powers of 𝔪 and Krull's intersection theorem. The nonzerodivisor result applies it to multiplication by f on S; the regular sequence result inducts along the list, applying the nonzerodivisor result to successive quotients, which stay flat local Noetherian over R. The exactness result applies the first criterion to the map N/g(P) → M induced by f, and the freeness result applies it to the map Sⁿ → M given by lifts of a fibre basis, together with Nakayama's lemma.

In the first criterion N has its R-action by restriction through S, and M needs only an R-module structure. The module docstring also announces exactness of a complex from exactness of its fibre (Tag 00MI); the file holds only the elementwise criterion at one index.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [00ME](https://stacks.math.columbia.edu/tag/00ME) | `Module.Flat.injective_and_flat_quotient_range_of_injective_mapQ_maximalIdeal_of_isNoetherianRing` | `N/𝔪N` is `N ⧸ 𝔪 • (⊤ : Submodule R N)` and `ū` the canonical `Submodule.mapQ` of `u`. The cokernel `M/u(N)` is `M ⧸ LinearMap.range u`, and the two conclusions are conjoined; see the module docstring. The non-Noetherian generalization is 046Y. |
| [00MF](https://stacks.math.columbia.edu/tag/00MF) | `Module.Flat.mem_nonZeroDivisors_and_flat_quotient_span_singleton_of_mem_nonZeroDivisors_maximalIdeal` | "Nonzerodivisor" is `nonZeroDivisors` at the level of rings, as in the source: `𝔪S` is `Ideal.map (algebraMap R S) (IsLocalRing.maximalIdeal R)` and `S/fS` is `S ⧸ Ideal.span {f}`. The two conclusions are conjoined, in the order of the sibling lemmas 00ME and 046Z rather than the source's. `IsNoetherianRing R` is redundant (faithful flatness descends the ascending chain condition) but is part of the tag's hypotheses; see the module docstring. |
| [00MG](https://stacks.math.columbia.edu/tag/00MG) | `Module.Flat.isRegular_and_flat_quotient_ofList_take_of_isRegular_maximalIdeal` | "Regular sequence" is `RingTheory.Sequence.IsRegular`, which is Definition 00LF verbatim, nonvanishing clause included, and the sequence is a `List S`. The fibre is `S ⧸ Ideal.map (algebraMap R S) (IsLocalRing.maximalIdeal R)` and `S/(f₁, …, f_i)` is `S ⧸ Ideal.ofList (fs.take i)`, quantified over all `i : ℕ` since `List.take` saturates. `IsNoetherianRing R` and `IsLocalHom (algebraMap R S)` are both redundant here but are part of the tag's hypotheses; see the module docstring. |
| [00MH](https://stacks.math.columbia.edu/tag/00MH) | `Module.Flat.free_and_flat_of_free_maximalIdeal` | "Nonzero" is `Nontrivial M`. The fibre ring is `S ⧸ Ideal.map (algebraMap R S) (IsLocalRing.maximalIdeal R)` and `M/𝔪M` is `M ⧸ 𝔪S • (⊤ : Submodule S M)`, whose `S/𝔪S`-module structure is `Module.instQuotientIdealSubmoduleHSMulTop`. The two conclusions are conjoined, in the source's order: `M` is free over `S`, `S` is flat over `R`. `IsNoetherianRing R` is unused but is part of the tag's hypotheses; see the module docstring. |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | III 4.6.7.1 | `Module.Flat.injective_and_flat_quotient_range_of_injective_mapQ_maximalIdeal_of_isNoetherianRing` |  |
| SGA | 3 V 7.2 | `Module.Flat.mem_nonZeroDivisors_and_flat_quotient_span_singleton_of_mem_nonZeroDivisors_maximalIdeal` |  |
| EGA | 0 15.1.16 | `Module.Flat.isRegular_and_flat_quotient_ofList_take_of_isRegular_maximalIdeal` | c) => a), M = B |
| EGA | IV 11.3.8 | `Module.Flat.isRegular_and_flat_quotient_ofList_take_of_isRegular_maximalIdeal` | (c) ⇒ (a), special case |
| EGA | 0 10.1.3 | `Module.Flat.free_and_flat_of_free_maximalIdeal` | special case |
| EGA | 0 10.2.4 | `Module.Flat.ker_eq_range_and_flat_quotient_range_of_mem_sup_smul_top` | b ⇒ a |
| EGA | IV 11.3.7 | `Module.Flat.ker_eq_range_and_flat_quotient_range_of_mem_sup_smul_top` | (b) ⇒ (a), special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Flat/LocalCriteria/FibreCriteria.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 37 declarations of the source file 33 are kept. The 4 left out are not needed by the results for which the extract is made: `Module.Flat.exactAt_and_flat_cokernel_of_exactAt_maximalIdeal`, `Stacks.Flatness.LocalExactnessCriterion.exactAt_succ_iff`, `Stacks.Flatness.LocalExactnessCriterion.mem_sup_range_of_exactAt`, `Stacks.Flatness.LocalExactnessCriterion.solution`.
- 1 command that is not a declaration is left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 7 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
