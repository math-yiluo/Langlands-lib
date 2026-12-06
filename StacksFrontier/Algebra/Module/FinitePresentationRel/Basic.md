# Modules finitely presented relative to a base ring

Module `StacksFrontier.Algebra.Module.FinitePresentationRel.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `R → A` be a ring map of finite type and `M` an `A`-module. `M` is finitely presented relative to `R` when it is finitely presented over `R[x_1, …, x_n]` for a surjection `α : R[x_1, …, x_n] → A`, the polynomial ring acting through `α`. The predicates `Module.FinitePresentationRel`, `AllPresentations` and `AllFPCovers` are defined in another file of the library; this file shows that the choice of presentation does not matter and derives permanence properties.

## Main results

- `Module.finitePresentationRel_tfae` (Tag 05GY): for `R → A` of finite type, equivalent are (1) `M` is finitely presented over the polynomial ring for some presentation, (2) for every presentation, (3) `M` is finitely presented over every finitely presented `R`-algebra `A'` surjecting onto `A`. `Module.finitePresentationRel_iff_allFPCovers` extracts (1) ⇔ (3). The implications are stated separately in the namespace `Module.FinitePresentationRel`: `allFPCovers_of_finitePresentationRel` (1) ⇒ (3), `allPresentations_of_allFPCovers` (3) ⇒ (2) and `finitePresentationRel_of_allPresentations` (2) ⇒ (1); only the last assumes `R → A` of finite type.
- `Module.finitePresentationRel_comp` (Tag 065C): for `R → A → B`, with `A` of finite presentation over `R`, a `B`-module finitely presented relative to `A` is finitely presented relative to `R`.

## Proofs

The key step (1) ⇒ (3) compares a presentation `R[x] → A` with a cover `A' → A` through the combined polynomial ring `R[x, y]`, which surjects onto both compatibly; finite presentation ascends along the first map, whose kernel is finitely generated, and descends along the second.

For 065C, a presentation `β : A[y_1, …, y_m] → B` over which `M` is finitely presented is composed with the surjection `R[x_1, …, x_{m+n}] ≅ R[x_1, …, x_n][y_1, …, y_m] → A[y_1, …, y_m]` obtained by applying a presentation `g : R[x_1, …, x_n] → A` with finitely generated kernel to the coefficients; its kernel is finitely generated, so finite presentation of `M` ascends to `R[x_1, …, x_{m+n}]`.

## Watch for

- In `Module.finitePresentationRel_tfae` and `Module.finitePresentationRel_iff_allFPCovers`, condition (3) is `AllFPCovers.{u}`: the covers `A'` range over the universe of `R` only. `allFPCovers_of_finitePresentationRel` gives (3) for covers in any universe.
- The opening comment says the three conditions imply that `M` is finitely presented over `A`; this file contains no statement of that implication.
- The comments also announce Tag 0671 (two-out-of-three along a short exact sequence) and Tag 0672 (direct summands); their sections contain no statement.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [05GY](https://stacks.math.columbia.edu/tag/05GY) | `Module.finitePresentationRel_tfae` |  |
| [065C](https://stacks.math.columbia.edu/tag/065C) | `Module.finitePresentationRel_comp` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Module/FinitePresentationRel/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 10 declarations of the source file 6 are kept. The 4 left out are not needed by the results for which the extract is made: `Module.finitePresentationRel_of_prod`, `Module.finitePresentationRel_of_surjective_of_finite`, `Module.finitePresentationRel_two_of_three`, `restrictScalarsAlong`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
