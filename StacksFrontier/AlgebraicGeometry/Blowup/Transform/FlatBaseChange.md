# Flat base change of blowups

Module `StacksFrontier.AlgebraicGeometry.Blowup.Transform.FlatBaseChange`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a flat morphism g : X₁ → X₂ and an ideal sheaf I on X₂, `exists_isPullback_blowUpToBase_comap` gives a morphism from the blowup of X₁ in the inverse-image ideal to the blowup of X₂ in I and shows the resulting square is Cartesian. The blowup universal property gives this morphism. On the fibre product, flat pullback preserves the effective Cartier inverse image of the centre, giving a map in the reverse direction to the blowup over X₁. The universal properties of the blowup and fibre product show that the maps are inverse.

The module docstring also announces the case of an open immersion, with the exceptional ideal restricting along it; that statement is not in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0805](https://stacks.math.columbia.edu/tag/0805) | `exists_isPullback_blowUpToBase_comap` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Blowup/Transform/FlatBaseChange.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 3 declarations of the source file 2 are kept. The 1 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.exists_iso_blowUp_comap_opens_exceptionalIdeal`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
