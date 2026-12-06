# Admissible blowups dominating proper modifications

Module `StacksFrontier.AlgebraicGeometry.Blowup.DominatedByBlowup`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a quasi-compact quasi-separated scheme `S` and a quasi-compact open `U`, `cartierBoundaryReduction` (Tag 080Y) exhibits a finitely presented blowup centre `I` disjoint from `U` whose exceptional divisor has support exactly the complement of the inverse image of `U`; this conclusion is the property `CartierBoundaryReduction S U`. Choose a finite type ideal sheaf cutting out `S ∖ U` (Tag 01PH); the exceptional ideal is its inverse image, so its support is the inverse image of that complement.

If `f : X ⟶ S` is proper and an isomorphism over `U`, `exists_isAdmissibleBlowup_dominating` produces a `U`-admissible blowup `b : S' ⟶ S` and `g : S' ⟶ X` with `g ≫ f = b`, given `CartierBoundaryReduction S U` and `StrictTransformOpenImmersion f U`, the conclusion of Tag 081S: a finitely presented centre `J` disjoint from `U` along which the strict transform of `X` is an open subscheme of the blowup. Take a `U`-admissible blowup `S₃` dominating the blowups in `I` and `J` (Tag 080N). On the blowup in `J` the strict transform has closed range, by properness, and contains every point over `U` off the exceptional divisor, whose complement is dense; so it contains the inverse image of `U`. Its pullback to `S₃` is an open immersion with closed range containing the inverse image of `U`, which is dense because on the blowup in `I` it is the complement of an effective Cartier divisor. Hence that pullback is an isomorphism, and composing its inverse with the map of the strict transform to `X` gives `g`. The module docstring also announces the variant with the boundary reduction supplied under quasi-compactness assumptions, which is not in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [080Y](https://stacks.math.columbia.edu/tag/080Y) | `cartierBoundaryReduction` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Blowup/DominatedByBlowup.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 9 declarations of the source file 8 are kept. The 1 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.exists_isAdmissibleBlowup_dominating_of_isCompact`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
