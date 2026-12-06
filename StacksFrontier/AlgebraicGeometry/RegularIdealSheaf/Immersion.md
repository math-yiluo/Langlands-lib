# Defining ideals and regularity conditions for immersions

Module `StacksFrontier.AlgebraicGeometry.RegularIdealSheaf.Immersion`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`kernelSubmodule f` is the sectionwise kernel of a morphism `f : M ⟶ N` of sheaves of modules, as a subsheaf of `M`; it is a sheaf because `N` is separated. For a morphism of schemes `j : Z ⟶ U` (in one universe), `definingIdealOfHom j` is the kernel of `O_U ⟶ j_* O_Z` as an ideal subsheaf of `O_U`: by `mem_definingIdealOfHom` a section lies in it exactly when its image in `j_* O_Z` vanishes, and `eq_definingIdealOfHom_of_mem_iff` says any ideal subsheaf with that membership description equals it. For an immersion `i : Z ⟶ X`, `definingIdeal i` is `definingIdealOfHom i.liftCoborder`, the ideal of the closed factor of `i` into the open `i.coborderRange`, the complement of `closure (range i) \ range i`.

`IsRegularImmersion`, `IsKoszulRegularImmersion` and `IsQuasiRegularImmersion` ask that `definingIdeal i` be a regular, Koszul-regular or quasi-regular ideal sheaf on `i.coborderRange`. `isKoszulRegularImmersion_iff` lets the Koszul condition be read off any ideal subsheaf `J` with `J = definingIdeal i`.

`le_coborderRange_of_isClosedImmersion`: if `i` factors as a closed immersion `j : Z ⟶ U` followed by the inclusion of an open `U`, then `U ≤ i.coborderRange`. The proof pulls the closure of the image back along the open map `U.ι`, which gives the closed set `range j`.

The module docstring also announces an H₁-regular condition and the analogous `_iff` lemmas for the other conditions; of these the file holds only `isKoszulRegularImmersion_iff`. Independence of the open is not proved here.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [063J](https://stacks.math.columbia.edu/tag/063J) | `IsRegularImmersion` | part (1): regular immersion |
| [063J](https://stacks.math.columbia.edu/tag/063J) | `IsKoszulRegularImmersion` | part (2): Koszul-regular immersion |
| [063J](https://stacks.math.columbia.edu/tag/063J) | `IsQuasiRegularImmersion` | part (4): quasi-regular immersion |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 6 VII 1.4 | `IsKoszulRegularImmersion` | regular immersion |
| EGA | IV 16.9.2 | `IsQuasiRegularImmersion` | quasi-regular |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/RegularIdealSheaf/Immersion.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 17 declarations of the source file 10 are kept. The 7 left out are not needed by the results for which the extract is made: `Stacks.AlgebraicGeometry.RegularIdealSheaf.IsH1RegularImmersion`, `Stacks.AlgebraicGeometry.RegularIdealSheaf.eq_definingIdeal_of_mem_iff`, `Stacks.AlgebraicGeometry.RegularIdealSheaf.isH1RegularImmersion_iff`, `Stacks.AlgebraicGeometry.RegularIdealSheaf.isQuasiRegularImmersion_iff`, `Stacks.AlgebraicGeometry.RegularIdealSheaf.isRegularImmersion_iff`, `Stacks.AlgebraicGeometry.RegularIdealSheaf.mem_definingIdeal`, `Stacks.AlgebraicGeometry.RegularIdealSheaf.mem_kernelSubmodule`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 2 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
