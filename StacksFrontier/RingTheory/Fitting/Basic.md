# Fitting ideals and their basic operations

Module `StacksFrontier.RingTheory.Fitting.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `R` be a commutative ring and `M` a finite `R`-module.

## Main definitions and results

- `fittingIdeal k`, for `k : ℤ`: zero for `k < 0`; for `k ≥ 0` it chooses a surjection `f : Rⁿ → M`, takes the matrix whose columns are all elements of `ker f`, and forms the ideal of its minors of size `n − k` (truncated subtraction). `fittingIdeal_eq_bot_of_lt_zero` records the negative degrees.
- `fittingIdeal_eq_minorIdeal_of_presentation`: for any matrix `A` with rows indexed by `Fin n` and any index set of columns, an isomorphism of `Rⁿ` modulo the span of the columns of `A` with `M` gives `fittingIdeal k = minorIdeal A (n − k)` for `k : ℕ`.
- `fittingIdeal_basic_properties`, in natural degrees: the degree-`n` ideal is the unit ideal when `n` elements generate `M`; for a finite `M'`, the degree-`l` ideal of `M × M'` is `∑_{k ≤ l} Fit_k(M) · Fit_{l−k}(M')` (and `Fit_0(M × M') = Fit_0(M) · Fit_0(M')`); the ideals of `S ⊗[R] M` are the extensions of those of `M`; they are finitely generated when `M` is finitely presented; they increase along a surjection `M → M'`; `Fit_0(M)` lies in the annihilator and its zero locus is the support of `M`; and `Fit_0(R ⧸ I) = I`.
- `fittingIdeal_eq_of_linearEquiv` (natural degrees) and `fittingIdeal_eq_of_linearEquiv_int` (integer degrees): invariance under isomorphism.
- `fittingIdeal_fin_eq_bot_or_top`: `Fit_k(Rⁿ)` is `⊥` for `k < n` and `⊤` otherwise.
- `minorIdeal_map`: the extension of `minorIdeal A r` along a ring map `φ` is `minorIdeal (A.map φ) r`.

Presentation independence comes from the invariance of minor ideals under isomorphic quotients (Tag 07Z8, from `StacksFrontier.LinearAlgebra.Matrix.MinorIdealInvariance`). The product formula uses minors of a block diagonal matrix, base change uses `minorIdeal_map` and right exactness of the tensor product, the annihilator inclusion uses the adjugate, and for the support each annihilator element `x` gives `xⁿ` as a determinant of relations.

## Watch for

The definition allows infinitely many relation columns. The module docstring also announces `isClosed_support_and_isCompact_compl_support` and `fittingIdeal_quotient_and_prod`, which are not in this file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [07Z9](https://stacks.math.columbia.edu/tag/07Z9) | `fittingIdeal` |  |
| [07Z9](https://stacks.math.columbia.edu/tag/07Z9) | `fittingIdeal_eq_minorIdeal_of_presentation` |  |
| [07ZA](https://stacks.math.columbia.edu/tag/07ZA) | `fittingIdeal_basic_properties` |  |
| [07ZB](https://stacks.math.columbia.edu/tag/07ZB) | `fittingIdeal_fin_eq_bot_or_top` |  |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 7 VI 4.16 | `fittingIdeal` |  |
| SGA | 7 VI 4.16 | `fittingIdeal_eq_minorIdeal_of_presentation` | partial |
| SGA | 7 VI 5.1 | `fittingIdeal_basic_properties` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Fitting/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 46 declarations of the source file 34 are kept. The 12 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 3 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above; the source's 2 others belong to declarations left out.
