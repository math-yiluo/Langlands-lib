# Flatness from flatness modulo every ideal power

Module `StacksFrontier.RingTheory.Flat.AdicFiltration`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`Module.Flat.of_flat_quotient_pow`: let `R → S` be a map of Noetherian rings, `I` an ideal of `R` and `M` a finite `S`-module (with compatible `R`-structure). If `M/IⁿM` is flat over `R/Iⁿ` for every `n ≥ 1`, then for every prime `q` of `S` with `IS ⊆ q`, any localization `Mq` of `M` at `q` (given by `IsLocalizedModule.AtPrime q f`) is flat over `R`. Taking `S` local, `q` its maximal ideal and `Mq = M` gives flatness of `M` itself.

The proof treats the model `LocalizedModule q.primeCompl M` and transports. Artin–Rees shows that an element of the Krull intersection `⋂ₙ (IS)ⁿ(M ⊗_R I)` is killed by an element outside `q`; with flatness modulo the powers of `I` this makes `Mq ⊗_R I → Mq` injective. The local criterion of flatness over the localization of `R` at `q ∩ R` then gives flatness there, hence over `R`.

The module docstring also announces a criterion lifting flatness from `M/IM` to `M/Iᵏ⁺¹M` and the declarations `Module.flat_quotient_pow_succ_of_flat_quotient_of_exact` and `Stacks.Flatness.AdicFiltrationLifting.solution`; these are not in this file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0523](https://stacks.math.columbia.edu/tag/0523) | `of_flat_quotient_pow` | Both statements: the second is the case where `S` is local, `q` is its maximal ideal and the localization is taken to be `M` itself. `M/IⁿM` is `M ⧸ (I ^ n • ⊤ : Submodule R M)` and `M_q` is given by `IsLocalizedModule.AtPrime q f`; see the module docstring. |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | 0 10.2.1 | `flat_of_flat_quotient_pow_localizedModule` | d ⇒ a |
| EGA | 0 10.2.1 | `of_flat_quotient_pow` | d ⇒ a |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Flat/AdicFiltration.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 14 declarations of the source file 7 are kept. The 7 left out are not needed by the results for which the extract is made: `Module.flat_quotient_pow_succ_of_flat_quotient_of_exact`, `Stacks.Flatness.AdicFiltrationLifting.exact_rTensor_of_exact_lTensor`, `Stacks.Flatness.AdicFiltrationLifting.flat_quotient_smul_top_of_flat_quotient_smul_top_of_exact`, `Stacks.Flatness.AdicFiltrationLifting.injective_of_exact_comp_of_surjective`, `Stacks.Flatness.AdicFiltrationLifting.rTensor_subtype_map_mk_injective_of_exact`, `Stacks.Flatness.AdicFiltrationLifting.solution`, `Stacks.Flatness.ArtinReesLocalization.solution`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 2 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
