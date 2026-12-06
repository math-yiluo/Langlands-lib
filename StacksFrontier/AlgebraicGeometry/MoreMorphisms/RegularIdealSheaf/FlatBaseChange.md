# Flat base change of regular and Koszul-regular immersions

Module `StacksFrontier.AlgebraicGeometry.MoreMorphisms.RegularIdealSheaf.FlatBaseChange`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a Cartesian square exhibiting an immersion j as the base change of an immersion i along a flat map g, `isRegularImmersion_of_isPullback_of_flat` and `isKoszulRegularImmersion_of_isPullback_of_flat` carry the respective property from i to j. These versions assume both maps are immersions. For the chosen pullback, `isKoszulRegularImmersion_pullback_snd_of_flat` gives this directly for the second projection (Tag 067P, Koszul case).

The closed-immersion lemmas `isRegularIdealSheaf_definingIdealOfHom_of_isPullback_of_flat` and `isKoszulRegularIdealSheaf_definingIdealOfHom_of_isPullback_of_flat` concern the defining ideal sheaves themselves. On compatible affine opens the new kernel is the extension of the old kernel, so generators map to generators. Flatness preserves weak regularity of the sequence and positive-degree Koszul exactness, respectively. For a general immersion the proof first forms the Cartesian square of closed factors on the preimage of the coborder open. The module docstring also announces the regular version for the chosen pullback and the `H₁`-regular and quasi-regular versions of all three statements; they are not in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [067P](https://stacks.math.columbia.edu/tag/067P) | `isKoszulRegularImmersion_pullback_snd_of_flat` | koszul |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/MoreMorphisms/RegularIdealSheaf/FlatBaseChange.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 16 declarations of the source file 9 are kept. The 7 left out are not needed by the results for which the extract is made: `Stacks.AlgebraicGeometry.isH1RegularIdealSheaf_definingIdealOfHom_of_isPullback_of_flat`, `Stacks.AlgebraicGeometry.isH1RegularImmersion_of_isPullback_of_flat`, `Stacks.AlgebraicGeometry.isH1RegularImmersion_pullback_snd_of_flat`, `Stacks.AlgebraicGeometry.isQuasiRegularIdealSheaf_definingIdealOfHom_of_isPullback_of_flat`, `Stacks.AlgebraicGeometry.isQuasiRegularImmersion_of_isPullback_of_flat`, `Stacks.AlgebraicGeometry.isQuasiRegularImmersion_pullback_snd_of_flat`, `Stacks.AlgebraicGeometry.isRegularImmersion_pullback_snd_of_flat`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- The 3 references to EGA and SGA that the source writes as attributes of that library belong to declarations left out.
