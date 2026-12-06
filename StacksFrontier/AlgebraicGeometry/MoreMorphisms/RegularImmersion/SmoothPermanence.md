# Koszul regularity cancels a smooth ambient morphism

Module `StacksFrontier.AlgebraicGeometry.MoreMorphisms.RegularImmersion.SmoothPermanence`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`isKoszulRegularImmersion_of_comp_of_smooth`: let i : Y → X be an immersion and f : X → S a smooth morphism with i ≫ f also an immersion. If i ≫ f is Koszul-regular, then i is Koszul-regular (Tag 067S, Koszul case). The proof factors i as `graph i f` followed by the second projection of Y ×_S X; `graph i f` is the section of the first projection given by (𝟙, i) (`graph_fst`, `graph_snd`). The graph is a regular immersion as a section of a smooth morphism, hence Koszul-regular. The second projection is a flat base change of the Koszul-regular composite. Composition of Koszul-regular immersions gives the claim. The module docstring also announces the regular, `H₁`-regular and quasi-regular versions; they are not in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [067S](https://stacks.math.columbia.edu/tag/067S) | `isKoszulRegularImmersion_of_comp_of_smooth` | koszul_regular |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | I 5.3.11 | `graph` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/MoreMorphisms/RegularImmersion/SmoothPermanence.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 12 declarations of the source file 6 are kept. The 6 left out are not needed by the results for which the extract is made: `Stacks.AlgebraicGeometry.RegularIdealSheaf.isH1RegularImmersion_congr`, `Stacks.AlgebraicGeometry.RegularIdealSheaf.isH1RegularImmersion_of_comp_of_smooth`, `Stacks.AlgebraicGeometry.RegularIdealSheaf.isQuasiRegularImmersion_congr`, `Stacks.AlgebraicGeometry.RegularIdealSheaf.isQuasiRegularImmersion_of_comp_of_smooth`, `Stacks.AlgebraicGeometry.RegularIdealSheaf.isRegularImmersion_congr`, `Stacks.AlgebraicGeometry.RegularIdealSheaf.isRegularImmersion_of_comp_of_smooth`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
