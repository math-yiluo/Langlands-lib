# Local dimension and prime height under a closed immersion

Module `StacksFrontier.RingTheory.Spectrum.Prime.Codimension`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`PrimeSpectrum.localKrullDim_comap_add_height_eq_localKrullDim_add_height_comap` (Stacks 00P2): let `k` be a field, `f : S' → S` a surjective `k`-algebra map with `S'` of finite type over `k`, `x ∈ Spec S` and `x' = comap f x`. Then

`dim_{x'} Spec S' + height x = dim_x Spec S + height x'`

in `WithBot ℕ∞`, where `dim_x` is the local Krull dimension `TopologicalSpace.localKrullDim` (the infimum of the dimensions of the open neighbourhoods) and `height` is `Ideal.height` of the prime. The source's difference of differences is stated as this equality of sums, since subtraction in `WithBot ℕ∞` is truncated.

`S` is of finite type as a quotient of `S'`. By Lemma 00P1 each local dimension is the height plus the transcendence degree over `k` of the residue field, and the two residue fields are isomorphic `k`-algebras because `f` is surjective on stalks; this comparison is a private lemma.

The first module docstring names as its main result a declaration that is not in the file; the identity is the theorem above.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [00P2](https://stacks.math.columbia.edu/tag/00P2) | `localKrullDim_comap_add_height_eq_localKrullDim_add_height_comap` | `dim_x X` is `TopologicalSpace.localKrullDim`, Definition 0055 (4), and `height 𝔭` is `Ideal.height`, as in the sibling 00P1; the source's difference of differences is stated as the equivalent equality of sums, subtraction in `WithBot ℕ∞` being truncated. See the module docstring. |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Spectrum/Prime/Codimension.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 3 declarations of the source file 2 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.Spectrum.RelativeCodimension.solution`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
