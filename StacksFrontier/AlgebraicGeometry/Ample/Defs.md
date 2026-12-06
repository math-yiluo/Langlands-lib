# The affine nonvanishing definition of ampleness

Module `StacksFrontier.AlgebraicGeometry.Ample.Defs`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For an invertible `𝒪_X`-module L, `AlgebraicGeometry.Scheme.Modules.StacksIsAmple` requires X quasi-compact and every point to lie in an affine nonvanishing open of a global section of `L^(⊗n)` for some `n ≥ 1`. `StacksIsAmple.compactSpace` and `StacksIsAmple.exists_affine_nonvanishingLocus` project to those two conditions. The entire nonvanishing open must be affine, not merely some smaller neighbourhood, and the choice of section and degree may depend on the point.

The instance `AlgebraicGeometry.Scheme.Modules.isInvertible_tensorPower` makes each integer tensor power of L invertible, by `Stacks.SheafOfModules.Invertible.tensorPower_isInvertible`. The hypothesis on L is written with `AlgebraicGeometry.SheafOfModules.IsInvertible` and the conclusion with `Stacks.SheafOfModules.IsInvertible`; the first is an abbreviation of the second, although the comments speak of two classes. The module docstring calls the definition and its two projections by their names in the source and announces an unfolding lemma that is not in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [01PS](https://stacks.math.columbia.edu/tag/01PS) | `StacksIsAmple` |  |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | II 4.5.3 | `StacksIsAmple` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Ample/Defs.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 7 declarations of the source file 6 are kept. The 1 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.Scheme.Modules.isAmple_iff`.
- Renamed, the source's name being declared elsewhere as well (`licenses/Stacks/STX-RENAMES.tsv.md`): `AlgebraicGeometry.Scheme.Modules.IsAmple` is `AlgebraicGeometry.Scheme.Modules.StacksIsAmple` here; `AlgebraicGeometry.Scheme.Modules.IsAmple.compactSpace` is `AlgebraicGeometry.Scheme.Modules.StacksIsAmple.compactSpace` here; `AlgebraicGeometry.Scheme.Modules.IsAmple.exists_affine_nonvanishingLocus` is `AlgebraicGeometry.Scheme.Modules.StacksIsAmple.exists_affine_nonvanishingLocus` here.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
