# Localizing a pullback square of commutative rings

Module `StacksFrontier.RingTheory.FibreProduct.Localization`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Localizing a pullback square of commutative rings at an element of the pullback and at its images preserves the pullback.

`RingFibreProduct.isPullback_localization_away` starts with maps `s : B → R` and `t : R' → R` and projections presenting `B'` as their pullback in `CommRingCat`. For `h ∈ B'` projecting to `g ∈ B` and `f ∈ R'` with `s(g) = t(f)`, the canonical localization maps exhibit `B'_h` as the pullback of `B_g` and `R'_f` over `R[1/s(g)]`.

The proof writes the original pullback as the kernel of the `B'`-linear difference map from `B × R'` to `R`. Localization preserves injectivity of the inclusion and exactness at the product. The resulting bijection on compatible pairs gives the pullback in `CommRingCat`.

The four rings share a universe, and each localization in the statement inverts the powers of a single element.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [01Z8](https://stacks.math.columbia.edu/tag/01Z8) | `isPullback_localization_away` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/FibreProduct/Localization.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
