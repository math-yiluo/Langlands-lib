# Smoothness and regularity at closed points over an algebraically closed field

Module `StacksFrontier.RingTheory.Smooth.RegularLocalRing.ClosedPointRegularity`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`Algebra.isSmoothAt_tfae_of_isAlgClosed` (Stacks 00TS), a restatement of `Stacks.Smooth.ClosedPointRegularity.solution`. Let `k` be an algebraically closed field, `S` a finite type `k`-algebra, `𝔪` a maximal ideal of `S` and `Sₘ` any localization of `S` at `𝔪`. The following are equivalent:

1. `Sₘ` is a regular local ring;
2. `dim_{S/𝔪} (S/𝔪) ⊗_S Ω_{S/k} ≤ dim Sₘ` (Krull dimension, in `WithBot ℕ∞`);
3. the same with equality;
4. `S_g` is smooth over `k` for some `g ∉ 𝔪`;
5. `Algebra.IsSmoothAt k 𝔪`.

The fibre `(S/𝔪) ⊗_S Ω_{S/k}` has the dimension of the cotangent space `𝔪/𝔪²` (Lemma 00TR, which uses that `k` is algebraically closed), and this equals the cotangent dimension of `Sₘ`; since the Krull dimension of a Noetherian local ring is at most its cotangent dimension, (1), (2) and (3) are equivalent. (4) ⇔ (5) is Mathlib's openness of the smooth locus.

For (1) ⇔ (5), write `S` as a quotient of `k[x₁, …, x_m]` and let `A` be the localization at the maximal ideal over `𝔪`: `A` is regular, formally smooth over `k`, with `Ω_{A/k}` free of rank `dim A`, and `A → S_𝔪` is surjective with kernel `I`. Mathlib's criterion `Algebra.FormallySmooth.iff_injective_cotangentComplexBaseChange_residueField` and rank–nullity give: `S_𝔪` is formally smooth over `k` iff `μ(I) + dim_κ κ ⊗ Ω_{S_𝔪/k} = dim A`, where `μ(I)` is the minimal number of generators of `I`. Krull's height theorem `dim A ≤ dim S_𝔪 + μ(I)` turns this into regularity, and conversely Lemma 00SE turns regularity into `dim S_𝔪 + μ(I) = dim A`. Regularity passes from `Localization.AtPrime 𝔪` to `Sₘ` along a ring isomorphism.

The helper lemmas are private to the namespace `Stacks.Smooth.ClosedPointRegularity`.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [00TS](https://stacks.math.columbia.edu/tag/00TS) | `Algebra.isSmoothAt_tfae_of_isAlgClosed` | The residue field `κ(𝔪)` is `S ⧸ 𝔪`, and the fibre `Ω_{S/k} ⊗_S κ(𝔪)` is the base change `(S ⧸ 𝔪) ⊗[S] Ω[S⁄k]`, whose factors are transposed so that the left one carries the scalar action making it a `κ(𝔪)`-vector space. `dim S_𝔪` is `ringKrullDim Sₘ` for an arbitrary model `Sₘ` of the localization, matching Mathlib's `IsRegularLocalRing`. The source's item (4) is stated twice, as the existential and as Mathlib's `Algebra.IsSmoothAt`; those are items 4 and 5. See the module docstring. |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 1 IV 4.4 | `finrank_baseChange_of_free` | (i)⇒(vi), dimension form |
| EGA | 0 22.6.4 | `formallySmooth_iff_spanFinrank_add_finrank_kaehler` | special case |
| SGA | 1 II 4.10 | `formallySmooth_iff_spanFinrank_add_finrank_kaehler` | (i)⇔(iii), special case |
| SGA | 1 II 4.14 | `formallySmooth_iff_spanFinrank_add_finrank_kaehler` | (i)⇔(iii), special case |
| EGA | 0 19.6.4 | `formallySmooth_iff_isRegularLocalRing_localizationAtPrime` | a ⇔ c, special case |
| SGA | 1 II 5.9 | `formallySmooth_iff_isRegularLocalRing_localizationAtPrime` | (ii) ⇒ (i) |
| EGA | 0 22.6.7 | `Algebra.isSmoothAt_tfae_of_isAlgClosed` | alg. closed k, max ideal |
| EGA | IV 17.15.5 | `Algebra.isSmoothAt_tfae_of_isAlgClosed` | affine, k alg closed |
| EGA | IV 17.15.9 | `Algebra.isSmoothAt_tfae_of_isAlgClosed` | k alg closed, closed pt |
| SGA | 1 II 5.3 | `Algebra.isSmoothAt_tfae_of_isAlgClosed` | alg. closed k, max ideal |
| SGA | 1 II 5.5 | `Algebra.isSmoothAt_tfae_of_isAlgClosed` | alg closed k, closed pt |
| SGA | 1 II 5.9 | `Algebra.isSmoothAt_tfae_of_isAlgClosed` | k alg closed, closed pt |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Smooth/RegularLocalRing/ClosedPointRegularity.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 12 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
