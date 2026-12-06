# Closed immersions from eventual graded surjectivity

Module `StacksFrontier.AlgebraicGeometry.RelativeProjChain.EventualSurjective`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

If a map ψ : A → B of nonnegatively graded commutative rings is surjective in each sufficiently large degree, `surjective_awayMap_of_eventually_surjective` shows that the map of degree-zero homogeneous localizations at f and ψ(f) is surjective for every positive-degree homogeneous f. Multiply numerator and denominator by the same power of ψ(f) until the numerator has a degree in the surjective range.

`mapDomain_eq_top_of_eventually_surjective` proves that the domain of the induced Proj map is all of Proj B (part (1) of Tags 01N0 and 01N1). At each point a positive-degree homogeneous element outside its prime has a large power in the image. `isClosedImmersion_mapHom_of_eventually_surjective` then proves that the glued map on this domain is a closed immersion: over the standard opens it is the map of affine spectra of the degree-zero localization surjections. The hypothesis need not give the inclusion of the irrelevant ideal of B in the extended irrelevant ideal of A that Mathlib's `Proj.map` needs, which is why the glued `mapHom` is used. The module docstring also announces the same statement for the morphism of the bundled `projMapData`; that form is not in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [01N1](https://stacks.math.columbia.edu/tag/01N1) | `mapDomain_eq_top_of_eventually_surjective` | part (1): the domain is all of Proj |
| [01N0](https://stacks.math.columbia.edu/tag/01N0) | `mapDomain_eq_top_of_eventually_surjective` | part (1): U(ψ) = Proj B when A_d → B_d is surjective for all d ≫ 0 |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | II 2.9.2 | `isClosedImmersion_mapHom_of_eventually_surjective` | (i) |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/RelativeProjChain/EventualSurjective.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 9 declarations of the source file 8 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.AlgebraicGeometry.RelativeProjChain.isClosedImmersion_projMapData_hom_of_eventually_surjective`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
