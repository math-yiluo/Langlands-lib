# Flatness of the left term of a short exact sequence

Module `StacksFrontier.Algebra.Category.ModuleCat.Sheaf.FlatTwoOutOfThree`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

On a site (C,J) with a sheaf R of commutative rings, `Stacks.SheafOfModules.FlatTwoOutOfThree.isFlat_left_of_shortExact` shows that the left term of a short exact sequence of sheaves of R-modules is flat if the middle and right terms are flat. For an injection of sheaves A ⟶ B, tensoring the given sequence by A yields a mono from the left to the middle term because the right term is flat. The middle term preserves monos under tensor, so naturality of the map from the left term to the middle term forces the left term to preserve the given mono after tensoring.

The lemma `isFlat_of_mono_sheafTensor_map` converts preservation of monomorphisms by left tensor into flatness: tensor already preserves cokernels and zero maps, hence in this case it preserves homology and kernels, and symmetry gives exactness of right tensor.

The sheaf assertions use weak sheafification of abelian presheaves and its local-bijectivity characterization, at the section universe of R. The docstring's middle-term and presheaf assertions are not results of this file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [03EY](https://stacks.math.columbia.edu/tag/03EY) | `isFlat_left_of_shortExact` | sheaves, part (2) |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 4 XVII 4.1.1 | `isFlat_left_of_shortExact` | (i) |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Category/ModuleCat/Sheaf/FlatTwoOutOfThree.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 17 declarations of the source file 4 are kept. The 13 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 2 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
