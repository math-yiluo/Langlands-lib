# Universal injectivity and testing on stalks

Module `StacksFrontier.RingTheory.Flat.UniversallyInjective`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

A linear map `f : M →ₗ[R] N` is universally injective if `f ⊗ id_Q` (`f.rTensor Q`) is injective for every `R`-module `Q`.

## Main definitions and results

- `UniversallyInjective f` (Tag 058I): the test modules `Q` lie in the universe of `M` and `N`. `Stacks.UniversalInjectivity.LocalizationCriteria.UniversallyInjective` is the same notion with the test universe as an explicit parameter.
- `Module.Flat.rTensor_injective_iff_injective_mapQ_smul_top` (Tag 0AS5, equal to `Stacks.UniversalInjectivity.FGIdealTest.solution`): for `R : Type u` with `Small.{v} R`, modules `M M' : Type v` and `M'` flat, `f : M →ₗ[R] M'` is universally injective if and only if `M ⧸ I • ⊤ → M' ⧸ I • ⊤` is injective for every finitely generated ideal `I`. The proof passes from finitely generated ideals to all ideals, so `f ⊗ R/I` is injective; then to finite modules by a filtration with cyclic quotients and the four lemma `Stacks.UniversalInjectivity.FGIdealTest.injective_middle_of_exact`; then to all `Q` by the characterization of universally exact sequences. `Stacks.UniversalInjectivity.FGIdealTest.injective_mapQ_iff` says when an induced map of quotients is injective.
- For `R → S`, a map `f : M →ₗ[S] M'` and a prime `q` of `S` over `p = q.under R`, `localizedMapR f q` and `localizedMapRp f q` are `f_q : M_q → M'_q` as a map of `R`-modules and of `R_p`-modules; `algebraRpSq`, `moduleRpMq` and `towerRpSqMq` provide the structures (all in `Stacks.UniversalInjectivity.LocalizationCriteria`).
- `Stacks.UniversalInjectivity.LocalizationCriteria.universally_injective_check_stalks` (Tag 05CL): five conditions are equivalent: `f` is universally injective over `R`; `f_q` is, over `R`, for every prime `q` of `S`; for every maximal ideal; and the last two over `R_p` instead of `R`. Universal injectivity is tested on modules in `Type (max u t)`, `R : Type u`. The implications are the theorems `localizedMapR_rTensor_injective`, `universallyInjective_of_localizedMapR_maximal` and the four `universallyInjective_localizedMapR…`/`universallyInjective_localizedMapRp…` lemmas. Their proofs commute tensor products with localization and detect injectivity of the `S`-linear map `f ⊗ id_Q` at maximal ideals of `S`.

## Watch for

The module docstring also announces a flatness criterion through universally exact sequences, stability under tensoring and composition, faithfully flat ring maps, reflection of injections, surjections and isomorphisms along universally injective ring maps, a lemma on derivations of `p`-th powers, and the definitions `IsPureMono`, `UniversallyInjectivePoly` and `baseChangeUnit`; none of these is in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0AS5](https://stacks.math.columbia.edu/tag/0AS5) | `Module.Flat.rTensor_injective_iff_injective_mapQ_smul_top` | `M/IM` is `M ⧸ I • ⊤` and the induced map is `Submodule.mapQ` along `f`; the left-hand side spells out universal injectivity, which `Mathlib` has no name for. |
| [058I](https://stacks.math.columbia.edu/tag/058I) | `UniversallyInjective` | universally injective |
| [05CL](https://stacks.math.columbia.edu/tag/05CL) | `universally_injective_check_stalks` |  |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | IV 11.9.14 | `UniversallyInjective` | special case |
| EGA | IV 11.9.18 | `UniversallyInjective` | special case |
| SGA | 1 II 4.5 | `UniversallyInjective` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Flat/UniversallyInjective.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 50 declarations of the source file 30 are kept. The 20 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 3 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above; the source's 25 others belong to declarations left out.
