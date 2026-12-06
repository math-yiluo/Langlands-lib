# Smoothness and regularity when the residue extension is separable

Module `StacksFrontier.RingTheory.Smooth.RegularLocalRing.SeparableResidueRegular`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`Algebra.isSmoothAt_iff_isRegularLocalRing` (Stacks 00TV), a restatement of `Stacks.Smooth.SeparableResidueRegular.solution`. Let `k` be a field, `S` a finite type `k`-algebra, `q` a prime of `S` whose residue field `κ(q)` is separable over `k` in the sense of Definition 030O (2) (`Algebra.StacksIsSeparableExtension`, which does not require `κ(q)/k` to be algebraic), and `Sq` any localization of `S` at `q`. Then `S` is smooth over `k` at `q` if and only if `Sq` is a regular local ring.

Smoothness gives regularity by Lemma 00TT (`Algebra.isSmoothAt_tfae_localKrullDim_and_isRegularLocalRing`). For the converse, the private estimate `finrank_tensor_kaehlerDifferential_le_height_add_trdeg` gives `dim_κ κ ⊗_S Ω_{S/k} ≤ height q + trdeg_k κ(q)`: for `R = S_q` with maximal ideal `𝔪` and residue field `κ`, the conormal sequence `𝔪/𝔪² → κ ⊗_R Ω_{R/k} → Ω_{κ/k} → 0` bounds the fibre by `dim_κ 𝔪/𝔪² + dim_κ Ω_{κ/k}`; regularity makes the first term `dim R`, and a separating transcendence basis gives `dim_κ Ω_{κ/k} ≤ trdeg_k κ`. By Lemma 00P1 the right-hand side is the local dimension of `Spec S` at `q`, so the inequality condition of Lemma 00TT holds. Only these inequalities are proved, where the source has equalities. The helper lemmas are private.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [00TV](https://stacks.math.columbia.edu/tag/00TV) | `Algebra.isSmoothAt_iff_isRegularLocalRing` | `κ(𝔮)` is `Ideal.ResidueField q`, and its separability over `k` is `Algebra.StacksIsSeparableExtension`, Definition 030O (2); that does not presuppose algebraicity, so it is not `Algebra.IsSeparable`. `S_𝔮` is an arbitrary model `Sq`, pinned by `IsLocalization.AtPrime Sq q`; regularity is `IsRegularLocalRing` (Definition 00KU) and smoothness at `𝔮` is `Algebra.IsSmoothAt`. The two-item enumeration is an `Iff`. Finite generation of `κ(𝔮)/k` is not assumed, being a consequence of `Algebra.FiniteType k S`. See the module docstring. |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | 0 20.4.7 | `KaehlerDifferential.span_image_D_of_adjoin_eq_top` |  |
| EGA | IV 17.15.1 | `Algebra.isSmoothAt_iff_isRegularLocalRing` | last assertion |
| EGA | 0 22.6.7 | `Algebra.isSmoothAt_iff_isRegularLocalRing` | separable residue field |
| SGA | 1 II 5.4 | `Algebra.isSmoothAt_iff_isRegularLocalRing` | affine local, κ(q)/k sep |
| SGA | 1 II 5.10 | `Algebra.isSmoothAt_iff_isRegularLocalRing` | affine case |
| SGA | 1 II 5.3 | `Algebra.isSmoothAt_iff_isRegularLocalRing` | regular ⇒ smooth |
| SGA | 1 II 5.9 | `Algebra.isSmoothAt_iff_isRegularLocalRing` | (i) <=> smooth in (ii) |
| EGA | IV 17.15.9 | `Algebra.isSmoothAt_iff_isRegularLocalRing` | a) |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Smooth/RegularLocalRing/SeparableResidueRegular.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 8 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
