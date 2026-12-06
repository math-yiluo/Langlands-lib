# Koszul regularity under base change when the quotient is flat

Module `StacksFrontier.RingTheory.Koszul.FlatQuotient`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For an algebra `B` over `A`, a finite sequence `f : Fin r → B` whose quotient `B ⧸ Ideal.span (Set.range f)` is flat over `A`, and any `A`-algebra `A'`, `Koszul.quasiRegular_and_h1Regular_baseChange_of_quotient_flat` proves two separate implications for the image `KoszulH1.fp f` (the elements fᵢ ⊗ 1) in `B ⊗[A] A'`: quasi-regularity of f gives quasi-regularity of the image, and H₁-regularity of f gives H₁-regularity of the image. For the first, flatness passes to the quotients by all powers of the ideal, which makes the canonical map of the image the base change of that of f, so bijectivity transfers. For the second, `KoszulH1.cmp_surjective` (surjectivity of the comparison map on first Koszul homology) carries vanishing across.

The file also holds `Koszul.quotientBaseChangeEquiv`, an isomorphism `(S ⧸ IS) ⊗[R ⧸ I] K ≃ K ⊗[R] S` for an `R ⧸ I`-algebra K; `Koszul.isQuasiRegular_map_of_flat`, quasi-regularity of the image of a list under a flat ring map; `Koszul.localizationFiberEquiv`, the fibre of an algebra over an ideal of a localization of the base as a base change; and `Koszul.essentiallyOfFinitePresentation_localization`.

The module docstring also announces the lifting of flatness and smoothness of such quotients across a locally nilpotent ideal (Tags 0CEQ and 0CER); neither is in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0CEP](https://stacks.math.columbia.edu/tag/0CEP) | `quasiRegular_and_h1Regular_baseChange_of_quotient_flat` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Koszul/FlatQuotient.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 53 declarations of the source file 45 are kept. The 8 left out are not needed by the results for which the extract is made: `Koszul.flat_quotient_of_flat_localizations`, `Koszul.flat_quotient_span_of_isQuasiRegular_of_locallyNilpotent`, `Koszul.isQuasiRegular_baseChange`, `Koszul.isRegular_fiber`, `Koszul.localizationFiberEquiv_mk`, `Koszul.quotientBaseChangeEquiv_tmul`, `Koszul.quotientSpanQuotientMapEquiv`, `Koszul.smooth_quotient_span_of_isQuasiRegular_of_locallyNilpotent`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
