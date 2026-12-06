# Relative finite presentation across a finite algebra

Module `StacksFrontier.Algebra.Module.FinitePresentationRel.Finite`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `R → A → B` be a tower of commutative rings, with both `A` and `B` finite type over `R` and `B` finite as an `A`-module. For a `B`-module `M` with compatible `A`-action, `Module.finitePresentationRel_iff_of_finite` proves that `M` is finitely presented relative to `R` over `A` exactly when it is finitely presented relative to `R` over `B`. Neither finiteness of `M` nor injectivity of `A → B` is a separate hypothesis.

Both sides are rewritten with `Module.finitePresentationRel_iff_allFPCovers` as condition (3) of Tag 05GY. Choose a presentation `α : A' = R[x_1, …, x_n] → A` and `A`-module generators `b_1, …, b_m` of `B`. Each `b_j` is integral over `A`, and `IsIntegral.exists_monic_aeval_map_eq_zero` lifts a monic equation of it to a monic `P_j` over `A'`. On `W = R[x_1, …, x_n, y_1, …, y_m]` let `δ : W → B` send `x_i` to the image of `α x_i` and `y_j` to `b_j`; it is surjective (`AlgHom.surjective_of_span_eq_top`) and kills the elements `P_j(y_j)` (`AlgHom.map_aeval_map_eq_zero`), which generate an ideal `I`. `Algebra.finite_finitePresentation_quotient_of_monic` shows that `C = W ⧸ I` is finite and finitely presented over `A'`: the images of the `y_j` are integral and generate `C`, and `C` is finitely presented over `R`.

By `fp_iff_of_finite_fp_algebra` (Tag 0564), `M` is finitely presented over `A'` through `α` if and only if it is over `C` through the map induced by `δ`. `Module.finitePresentation_of_allFPCovers_ascend` combines condition (3) for `A`, this equivalence, and 0564 for the finite, finitely presented `W`-algebra `C`, to make `M` finitely presented over `W` through `δ`; `Module.exists_fin_presentation_of_sum` then reindexes the variables by `Fin (n + m)`. `Module.finitePresentation_of_allFPCovers_descend` applies condition (3) for `B` to the surjection `C → B` and then the equivalence, giving finite presentation over `A'` through `α`.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [05H0](https://stacks.math.columbia.edu/tag/05H0) | `Module.finitePresentationRel_iff_of_finite` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Module/FinitePresentationRel/Finite.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
