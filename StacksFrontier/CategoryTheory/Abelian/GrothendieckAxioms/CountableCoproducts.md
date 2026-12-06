# Countable coproducts and sequential colimits

Module `StacksFrontier.CategoryTheory.Abelian.GrothendieckAxioms.CountableCoproducts`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

This file presents the colimit of a sequence in an abelian category as a cokernel between countable direct sums, and obtains countable direct sums from sequential colimits.

A `SystemOverNat` is a functor `F : ℕ ⥤ A`, with objects `Aₙ` and transition maps `fₙ : Aₙ ⟶ Aₙ₊₁`. `piMap : ∐ₙ Aₙ ⟶ colim Aₙ` is induced by the cocone maps and is an epimorphism (`epi_piMap`). In a preadditive category, `oneSubShift` is the endomorphism of `∐ₙ Aₙ` with `σₙ ≫ oneSubShift F = σₙ - fₙ ≫ σₙ₊₁` on the coprojections `σₙ`, and `oneSubShift F ≫ piMap F = 0` (`comp_oneSubShift_piMap`). By `oneSubShift_comp_sigmaComparison`, the coproduct comparison of an additive functor `G` intertwines the analogous map of the image system with `G.map (oneSubShift F)`.

In an abelian category:

- `exact_oneSubShift_piMap`: the sequence is exact in the middle whenever the coproduct and the colimit exist; `piMap` is a cokernel of `oneSubShift`, since a map killing `oneSubShift` has components forming a cocone.
- `hasColimitsOfShape_discrete_of_hasColimitsOfShape_nat`: colimits over `ℕ` give countable coproducts, as colimits of finite subsums, the initial segments being cofinal among finite subsets.
- `mono_oneSubShift`: if colimits over `ℕ` and countable coproducts exist and `colim : (ℕ ⥤ A) ⥤ A` preserves finite limits, `oneSubShift F` is a monomorphism; it is conjugate to the colimit of split monomorphisms between successive partial sums `A₀ ⊕ ⋯ ⊕ Aₙ₋₁`, using finality of the successor.
- `shortExact_oneSubShift_piMap`: under the same hypotheses, `0 ⟶ ∐ₙ Aₙ ⟶ ∐ₙ Aₙ ⟶ colim Aₙ ⟶ 0` is short exact (Tag 093W, Lemma 13.33.6).

The module docstring also announces that countable direct sums are exact; that result is not in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [093W](https://stacks.math.columbia.edu/tag/093W) | `hasColimitsOfShape_discrete_of_hasColimitsOfShape_nat` |  |
| [093W](https://stacks.math.columbia.edu/tag/093W) | `shortExact_oneSubShift_piMap` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Abelian/GrothendieckAxioms/CountableCoproducts.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 44 declarations of the source file 43 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.CountableCoproducts.preservesFiniteLimits_colim_discrete_of_hasColimitsOfShape_nat`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
