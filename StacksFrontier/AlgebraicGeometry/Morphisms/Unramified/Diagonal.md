# Open diagonals of unramified morphisms

Module `StacksFrontier.AlgebraicGeometry.Morphisms.Unramified.Diagonal`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Unramifiedness is equivalent to having an open-immersion diagonal for a morphism locally of finite type.

For `f : X ⟶ S` with `[Unramified f]`, the instance `Unramified.isOpenImmersion_diagonal` makes `pullback.diagonal f` an open immersion. The proof reads unramifiedness as local finite type together with formal unramifiedness, by `unramified_iff_locallyOfFiniteType_and_formallyUnramified`, and then applies Mathlib’s diagonal result for formal unramifiedness.

Conversely, `Unramified.of_isOpenImmersion_diagonal` gives unramifiedness if f is locally of finite type and its diagonal is an open immersion, using formal unramifiedness from the diagonal condition. The module docstring also announces the G-unramified converse and étale cancellation, which are not proved here.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [02GE](https://stacks.math.columbia.edu/tag/02GE) | `isOpenImmersion_diagonal` | part (1) |
| [02GE](https://stacks.math.columbia.edu/tag/02GE) | `of_isOpenImmersion_diagonal` | part (2) |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | IV 17.4.2 | `isOpenImmersion_diagonal` | a) ⇒ b) |
| SGA | 3 XI 1.3 | `isOpenImmersion_diagonal` | (a) => (b) |
| EGA | IV 17.4.1 | `isOpenImmersion_diagonal` | a) => b) |
| SGA | 1 I 3.4 | `isOpenImmersion_diagonal` | diagonal case (g = id) |
| SGA | 1 I 3.1 | `isOpenImmersion_diagonal` | (ii) => (iii) |
| EGA | IV 17.4.2 | `of_isOpenImmersion_diagonal` | b) ⇒ a) |
| SGA | 3 XI 1.3 | `of_isOpenImmersion_diagonal` | (b) => (a) |
| EGA | IV 17.4.1.2 | `of_isOpenImmersion_diagonal` | diagonal => unramified |
| EGA | IV 17.4.1 | `of_isOpenImmersion_diagonal` | b) => a) |
| SGA | 1 I 3.1 | `of_isOpenImmersion_diagonal` | (iii) => (ii) |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Morphisms/Unramified/Diagonal.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 4 declarations of the source file 2 are kept. The 2 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.Etale.of_comp_of_unramified`, `AlgebraicGeometry.GUnramified.of_isOpenImmersion_diagonal`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 14 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
