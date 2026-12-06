# Pseudo-coherence from local strictly perfect approximations in the derived category

Module `StacksFrontier.Topology.Sheaves.Cohomology.PseudoCoherence.DerivedCharacterization`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let X be a ringed space whose space, rings and modules share one universe u, and m ∈ ℤ. A complex K of 𝒪_X-modules is m-pseudo-coherent (`PseudoCoherence.IsPseudoCoherentComplexFrom K m`, Tag 08CB) when every point has an open neighbourhood U, a strictly perfect complex P on the open subspace U and a morphism of complexes β : P → K|_U with Hʲ(β) an isomorphism for j > m and Hᵐ(β) surjective. An object E of D(𝒪_X), the derived category of a `HasDerivedCategory` instance in a universe d, is m-pseudo-coherent (`IsPseudoCoherentFrom E m`) when it is the image of such a complex.

## Main results

- `isPseudoCoherentFrom_of_local_derived_approximation` (Tag 08CC part (1)): let K be a complex with Q(K) ≅ E. If every point has a neighbourhood U, a strictly perfect P on U and a morphism α : Q(P) → Q(K|_U) in the derived category of U with Hʲ(α) an isomorphism for j > m and Hᵐ(α) an epimorphism, then E is m-pseudo-coherent. The derived categories of the open subspaces are given instances in a universe d'.
- `isPseudoCoherentComplexFrom_of_iso` (Tag 08CC part (2)): if E is m-pseudo-coherent, every complex K with Q(K) ≅ E is m-pseudo-coherent.
- `local_derived_approximation_at`: a single approximation α as in part (1) over U ∋ x gives, over an open W ∋ x (inside U, which the statement omits), a strictly perfect P′ and a morphism of complexes β : P′ → K|_W with the same two properties.

`local_derived_approximation_at` applies an imported lemma (Tag 08C9 part (1)) on the open subspace U, which represents α by a morphism of complexes over an open V of U after restriction; it then moves this to the open of X that is the image of V, along an isomorphism between restriction to V inside U and restriction to that open. The two conditions on homology are carried from α to β by `localDerivedMap_homologyBounds`: for abelian categories C, D and an additive functor F that preserves finite limits and colimits, if β represents the image of α under F on derived categories, F carries the conditions on α to the same conditions on the homology of β. For part (2), the approximation of the m-pseudo-coherent representative K₀, viewed in the derived category, is composed with the image of Q(K₀) ≅ Q(K) under the derived restriction functor (restriction is exact); `local_derived_approximation_at` then applies.

The helpers `epi_map_iff_of_natIso`, `epi_homologyMap_mapHomologicalComplex` and `isIso_homologyMap_mapHomologicalComplex` say that isomorphic functors agree on epimorphy of images and that an exact functor preserves surjectivity and invertibility on Hⁱ.

## Watch for

Part (2) takes no derived category of the opens as a hypothesis: its proof uses Mathlib's `HasDerivedCategory.standard` on U.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [08CC](https://stacks.math.columbia.edu/tag/08CC) | `isPseudoCoherentFrom_of_local_derived_approximation` | part (1) |
| [08CC](https://stacks.math.columbia.edu/tag/08CC) | `isPseudoCoherentComplexFrom_of_iso` | part (2) |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 6 I 2.2 | `isPseudoCoherentComplexFrom_of_iso` | a) |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/Cohomology/PseudoCoherence/DerivedCharacterization.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
