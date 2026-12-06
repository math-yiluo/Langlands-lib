# The local dimension criterion for smoothness

Module `StacksFrontier.RingTheory.Smooth.RegularLocalRing.LocalDimensionCriterion`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`Algebra.isSmoothAt_tfae_localKrullDim_and_isRegularLocalRing` (Stacks 00TT), a restatement of `Stacks.Smooth.LocalDimensionCriterion.solution`. Let `k` be a field, `S` a finite type `k`-algebra, `x` a point of `X = Spec S` with prime `𝔮` and `Sq` any localization of `S` at `𝔮`. The following are equivalent:

1. `Algebra.IsSmoothAt k 𝔮`;
2. `dim_{κ(𝔮)} κ(𝔮) ⊗_S Ω_{S/k} ≤ dim_x X`;
3. the same with equality.

Here `dim_x X` is the local Krull dimension `localKrullDim (PrimeSpectrum S) x`, not the Krull dimension of `S_𝔮`. Moreover, if `S` is smooth at `𝔮`, then `Sq` is a regular local ring; this is a separate conjunct, not a fourth equivalent condition, since over a non-perfect field regularity does not imply smoothness.

Everything is deduced from the algebraically closed case, Lemma 00TS (`Algebra.isSmoothAt_tfae_of_isAlgClosed`), by one base change. Let `K` be the algebraic closure of `κ(𝔮)`, `T = K ⊗_k S` and `𝔪` the kernel of the map `T → K`, a maximal ideal over `𝔮` with residue field `K`. Base change preserves the local dimension (Lemma 00P4), which at the closed point `𝔪` is `dim T_𝔪`; it preserves the dimension of the fibre of the differentials, since `Ω_{T/K} = T ⊗_S Ω_{S/k}`; and `S` is smooth at `𝔮` exactly when `T` is smooth over `K` at `𝔪` (Lemma 00TG at one prime). The three conditions thus become items of Lemma 00TS for `T/K` at `𝔪`. That lemma also gives regularity of `T_𝔪`, and `S_𝔮 → T_𝔪` is a flat local homomorphism, so `S_𝔮` is regular by Lemma 00OF. The steps are private lemmas of the namespace `Stacks.Smooth.LocalDimensionCriterion`, the core one, `key_of_pushout`, stated for an abstract pushout square `k → K`, `k → S`, `S → T`.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [00TT](https://stacks.math.columbia.edu/tag/00TT) | `Algebra.isSmoothAt_tfae_localKrullDim_and_isRegularLocalRing` | `𝔮` and `x` are one datum `x : PrimeSpectrum S` with `𝔮 = x.asIdeal`; `dim_x X` is `TopologicalSpace.localKrullDim`, Topology Definition 0055 (4); `κ(𝔮)` is `Ideal.ResidueField x.asIdeal` and the fibre `Ω_{S/k} ⊗_S κ(𝔮)` is the base change `κ(𝔮) ⊗[S] Ω[S⁄k]`, whose factors are transposed so that the left one carries the scalar action making it a `κ(𝔮)`-vector space; `S_𝔮` is an arbitrary model `Sq`. The source's `moreover` is the final conjunct and not a fourth equivalent item, regularity being strictly weaker than smoothness over a nonperfect field. See the module docstring. |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 1 II 5.3 | `solution` | affine case |
| SGA | 1 II 5.3 | `Algebra.isSmoothAt_tfae_localKrullDim_and_isRegularLocalRing` | first assertion |
| EGA | IV 17.15.5 | `Algebra.isSmoothAt_tfae_localKrullDim_and_isRegularLocalRing` | affine case |
| SGA | 1 II 5.5 | `Algebra.isSmoothAt_tfae_localKrullDim_and_isRegularLocalRing` | affine (i)<=>(ii bis) |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Smooth/RegularLocalRing/LocalDimensionCriterion.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 4 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
