# Lifting injectivity from the closed fibre without Noetherian hypotheses

Module `StacksFrontier.RingTheory.Flat.LocalCriterionNonNoetherian`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

The file lifts injectivity on a residue fibre to injectivity of a module map with flat target. It also packages this conclusion with flatness of the cokernel.

Let R → S be a local map of commutative local rings that is essentially of finite presentation. Let u : M → N be S-linear with M and N finitely presented over S and N flat over R. Write 𝔪 for the maximal ideal of R. If M/𝔪M → N/𝔪N is injective, `Module.Flat.injective_of_injective_mapQ_maximalIdeal` proves that u is injective. Under the same hypotheses, `Module.Flat.injective_and_flat_quotient_range_of_injective_mapQ_maximalIdeal` also gives R-flatness of N/u(M).

The proof spreads out the map over a filtered system of Noetherian local rings. Comparing membership in maximal-ideal multiples transfers fibre injectivity to the stage maps. The Noetherian lifting criterion gives injectivity wherever the target is flat, which holds cofinally, and injectivity passes to the colimit. The second conclusion uses the imported `Module.Flat.flat_quotient_range_of_injective_mapQ_maximalIdeal`.

The statements use the library's `RingHom.EssentiallyOfFinitePresentation` for the algebra hypothesis and require finite presentation of both modules. They allow independent universes via `ULift`. The fibre map is `Submodule.mapQ` applied to u after restricting scalars to R.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [046Y](https://stacks.math.columbia.edu/tag/046Y) | `Module.Flat.injective_and_flat_quotient_range_of_injective_mapQ_maximalIdeal` | `M/𝔪M` is `M ⧸ 𝔪 • (⊤ : Submodule R M)` and `ū` the canonical `Submodule.mapQ` of `u`. Hypothesis (1) is `RingHom.EssentiallyOfFinitePresentation` (Definition 00QM (2)), Mathlib having no such predicate. The cokernel `N/u(M)` is `N ⧸ LinearMap.range u`, and the two conclusions are conjoined; see the module docstring. |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 1 IV 5.7 | `Module.Flat.injective_and_flat_quotient_range_of_injective_mapQ_maximalIdeal` | (ii) ⟹ (i) |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Flat/LocalCriterionNonNoetherian.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
