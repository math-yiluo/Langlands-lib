# The relative Mayer–Vietoris long exact sequence of higher direct images

Module `StacksFrontier.Topology.Sheaves.Cohomology.RelativeMayerVietoris.LongExactSequence`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let f : X → Y be a morphism of ringed spaces (one universe throughout) and iU : U → X, iV : V → X, iW : W → X morphisms. `higherDirectImage f n` is Rⁿf_* on 𝒪_X-modules, the right derived functor of `modulePushforward f` (Tag 0715), and `restrictedHigherDirectImage f i n` is i^* followed by Rⁿ(i ≫ f)_*. A `RelativeMayerVietorisSequence f iU iV iW` consists of natural transformations

Rⁿf_* → Rⁿ(iU ≫ f)_* iU^* ⊞ Rⁿ(iV ≫ f)_* iV^* → Rⁿ(iW ≫ f)_* iW^* → Rⁿ⁺¹f_*

for n ∈ ℕ, exact at every term on every module (`MorphismPairExact p q`: p ≫ q = 0 and the short complex is exact), with the first map injective in degree 0.

## Main results

- `relativeMayerVietoris` (Tag 01EC): if iU, iV, iW are open immersions, the ranges of iU and iV cover X and the range of iW is their intersection, such a sequence exists (`Nonempty`). `relativeMayerVietorisSequence` is the explicit sequence under the same hypotheses.
- `pushforward_shortExact_on_injectives`: for opens U, V of X with U ⊔ V = X and an injective module I, the complex f_*I → f_*(I_U) ⊞ f_*(I_V) → f_*(I_{U∩V}) is short exact, where `restrictedPushforwardOpen f U` sends M to f_* of M restricted to U and pushed back to X. Its maps are `pushforwardToCover`, built from the units `pushforwardCoverUnit`, and `pushforwardToIntersection`, the difference of the restrictions `pushforwardCoverTransition`.
- `restrictedPushforwardRightDerivedIso`: for an open immersion i, the n-th right derived functor of `restrictedPushforwardOpen f (immImage i)` is `restrictedHigherDirectImage f i n`.
- `relativeMayerVietorisPlus` (Tag 01EC): under the same hypotheses a `RelativeMayerVietorisSequencePlus` exists, the version for the ℤ-indexed `higherDirectImagePlus f n`, the degree-n functor of the bounded below derived functor of f_*.

The sheaf-level Mayer–Vietoris sequence of an injective I splits, so it stays short exact after f_*. The long exact sequence of right derived functors of a short complex of functors that is short exact on injectives then gives the sequence, its terms identified through `restrictedPushforwardRightDerivedIso`, which uses that pullback along an open immersion is exact and preserves injectives. `nonempty_relativeMayerVietorisSequencePlus` turns any ℕ-indexed sequence into a ℤ-indexed one: through `higherDirectImagePlusIso` and `coverPlusIso` in degrees n ≥ 0, and by zero maps (`toCoverPlus`, `toIntersectionPlus`, `boundaryPlus`) in negative degrees, where the terms vanish (`isZero_higherDirectImagePlus_obj`, `isZero_restrictedHigherDirectImagePlus_obj`).

The file also has `rightDerivedMapIso` (isomorphic functors have isomorphic right derived functors) and small lemmas on `MorphismPairExact`.

## Watch for

The structures take arbitrary iU, iV, iW; the open-immersion and cover hypotheses appear only in `relativeMayerVietoris`, `relativeMayerVietorisPlus` and the construction `relativeMayerVietorisSequence`. The module docstring also announces an identification of the degree-zero maps of `relativeMayerVietorisSequence` with `pushforwardToCover` and `pushforwardToIntersection`, which the file does not contain.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0715](https://stacks.math.columbia.edu/tag/0715) | `higherDirectImage` | definition of R^i f_* |
| [01EC](https://stacks.math.columbia.edu/tag/01EC) | `relativeMayerVietoris` |  |
| [01EC](https://stacks.math.columbia.edu/tag/01EC) | `relativeMayerVietorisPlus` | bounded-below integer-indexed sequence |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/Cohomology/RelativeMayerVietoris/LongExactSequence.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 77 declarations of the source file 60 are kept. The 17 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
