# Derived limits and unbounded K-injective resolutions

Module `StacksFrontier.Algebra.Homology.DerivedCategory.DerivedLimits`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let A be an abelian category with countable products. A derived limit L of a tower (Xₙ, τₙ : Xₙ₊₁ → Xₙ) in D(A) fits in a distinguished triangle L → ∏ Xₙ → ∏ Xₙ → L[1] whose middle map has n-th component xₙ − τₙ(xₙ₊₁). With enough injectives and each Xₙ bounded below, `DerivedCategory.exists_isDerivedLimit_of_forall_isGE` shows that the product and a derived limit exist, by taking products of K-injective representatives. There need not be a uniform bound, and the conclusion does not impose a bound on L.

For a tower Iₙ of K-injective cochain complexes with degreewise split epic transitions, `CochainComplex.isKInjective_limit_and_isDerivedLimit_of_isSplitEpi` proves that the ordinary limit exists, is K-injective, and represents a derived limit. Products of the K-injectives compute the derived products, and the difference map gives a degreewise split short exact sequence with the limit as kernel. Given compatible quasi-isomorphisms from the truncations `τ_{≥ -n} K` to that tower, the same theorem compares the induced map K → lim Iₙ with maps to derived-limit triangles: it is a quasi-isomorphism exactly when every projection-compatible such map in D(A) is invertible.

When countable products are exact, `CochainComplex.isIso_of_isDerivedLimit_of_eventually_isIso_homologyMap` shows that a projection-compatible map Y → L is invertible if, in each cohomological degree r, the cohomology Hʳ(Xₙ) is zero before some index and the maps Hʳ(Y) → Hʳ(Xₙ) are isomorphisms from then on. Cohomology commutes with countable products here, so the long exact sequence identifies Hʳ(L) with the kernel of the difference map on cohomology. `CochainComplex.isIso_of_isDerivedLimit_of_quasiIso_truncGE` applies this to a tower resolving the truncations `τ_{≥ -n} K`. With enough injectives as well, a compatible tower of bounded-below injective resolutions of the truncations then makes K → lim Iₙ a quasi-isomorphism. This gives `CochainComplex.exists_quasiIso_isKInjective` for unbounded K.

The general lemmas `CochainComplex.map_pi_lift_comp_piComparison` and `CochainComplex.map_pi_lift_sub_comp_piComparison` say that the comparison H(∏ Xₙ) → ∏ H(Xₙ) carries the image of a map into the product, and, for additive H, of the difference map, to the corresponding map for the image system.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0BK7](https://stacks.math.columbia.edu/tag/0BK7) | `exists_isDerivedLimit_of_forall_isGE` |  |
| [070M](https://stacks.math.columbia.edu/tag/070M) | `isKInjective_limit_and_isDerivedLimit_of_isSplitEpi` |  |
| [090Y](https://stacks.math.columbia.edu/tag/090Y) | `exists_quasiIso_isKInjective` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Homology/DerivedCategory/DerivedLimits.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
