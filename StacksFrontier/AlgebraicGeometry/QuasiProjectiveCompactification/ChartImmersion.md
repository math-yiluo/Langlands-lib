# The coordinate-ratio test for an immersion into a Proj chart

Module `StacksFrontier.AlgebraicGeometry.QuasiProjectiveCompactification.ChartImmersion`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `A` be a graded commutative ring, `M` invertible on `T`, and `ψ` graded sections with values in its tensor powers. For a degree-one family `aⱼ` in `A`, `awayRatio` is `aⱼ/aᵢ` in the degree-zero localization at `aᵢ`; `specRatio` views it as a function on that spectrum. These functions generate the unit ideal (`span_range_specRatio`) since `awayRatio_self` gives `aᵢ/aᵢ = 1`. Given a map of the spectrum to a base `B`, `ratioHom` is the morphism to projective space over `B` determined by these functions.

Assume an isomorphism from the first tensor power of `M` to an invertible module `N` carries the values of the `aⱼ` to sections `tⱼ`. The nonvanishing opens of the two denominator sections agree (`nonvanishingOpen_eq_nvCover`), and `ratioOf_eq_resO_ratio` identifies the ratios on an open `W` contained in those opens. These identities use compatibility of restriction and scalar multiplication with the isomorphism.

Suppose a morphism `p : T ⟶ ℙⁿ_B` lies over a given `g : T ⟶ B` and agrees on the `i`-th nonvanishing open with the chart map pinned by the ratios of the `tⱼ`. If the map from the Proj chart to `B` is compatible with `g|W`, then `toSpecAway_comp_ratioHom` identifies the chart morphism followed by `ratioHom` with `p|W`. Comparing the base and projective components proves the identity. If `p` is an immersion, `isImmersion_toSpecAway` cancels the second factor to prove that the chart map is an immersion; the ratio map need not itself be an immersion. The module docstring calls the identity `toSpecAway_comp_eq`; in the file it is `toSpecAway_comp_ratioHom`.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/QuasiProjectiveCompactification/ChartImmersion.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
