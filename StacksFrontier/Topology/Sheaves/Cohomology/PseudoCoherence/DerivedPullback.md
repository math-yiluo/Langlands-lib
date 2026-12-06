# Derived pullback preserves pseudo-coherence

Module `StacksFrontier.Topology.Sheaves.Cohomology.PseudoCoherence.DerivedPullback`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let f : (X, 𝒪_X) → (Y, 𝒪_Y) be a morphism of ringed spaces, both with space, rings and modules in one universe u, and m ∈ ℤ. Derived categories are Mathlib's `HasDerivedCategory.standard`, made a local instance, and Lf^* is the total left derived functor `derivedPullback f` of the pullback of modules.

## Main results

- `isPseudoCoherentFrom_derivedPullback` (Tag 09U7): if E ∈ D(𝒪_Y) is m-pseudo-coherent, then Lf^*E ∈ D(𝒪_X) is m-pseudo-coherent. There are no further hypotheses on f or E.
- `isPseudoCoherentComplexFrom_modulePullback`: if P is a K-flat complex of 𝒪_Y-modules which is m-pseudo-coherent as a complex, its degreewise pullback f^*P is m-pseudo-coherent as a complex.
- `kFlat_restrictComplex`: the restriction of a K-flat complex to an open subspace V is K-flat. `kFlat_of_iso`: K-flatness passes to isomorphic complexes.
- `isIso_homologyMap_comp_isIso` and `epi_homologyMap_comp_isIso`: over an abelian category, if Hⁱ(φ) is an isomorphism, resp. an epimorphism, and ψ is an isomorphism of complexes, then Hⁱ(φ ≫ ψ) is one too.

The main theorem is the reduction of an imported file, which derives the statement for E from the complex-level statement for a K-flat representative, applied with `isPseudoCoherentComplexFrom_modulePullback`. For that, a point x of X is tested at f(x): there are an open V ∋ f(x), a strictly perfect Q on V and α : Q → P|_V with Hʲ(α) an isomorphism for j > m and Hᵐ(α) surjective. Over f⁻¹(V), the pullback of Q along the restricted morphism f|_{f⁻¹(V)} is strictly perfect (Tag 09U6); since Q and P|_V are both K-flat, an imported lemma shows that the pullback of α keeps the two properties on cohomology, and composing with the isomorphism between (f|_{f⁻¹(V)})^*(P|_V) and (f^*P)|_{f⁻¹(V)} gives the approximation. `kFlat_restrictComplex` holds because restriction to V is pullback along the open immersion of V, and pullback preserves K-flatness (Tag 06YC).

## Watch for

Pseudo-coherence is the library's `PseudoCoherence.IsPseudoCoherentFrom` (Tag 08CB), and K-flatness is taken for the tensor product of sheaves of modules of the ringed space.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [09U7](https://stacks.math.columbia.edu/tag/09U7) | `isPseudoCoherentFrom_derivedPullback` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/Cohomology/PseudoCoherence/DerivedPullback.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
