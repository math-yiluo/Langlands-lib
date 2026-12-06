# The rational surface singularity situation

Module `StacksFrontier.AlgebraicGeometry.ResolutionOfSurfaces.RationalSingularities.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`RationalSingularitySituation` records the standing data for Tag 0B4W: a two-dimensional local normal Nagata domain defining a rational singularity, a normal modification of its spectrum, and an indexing of the irreducible components of the fibre over the closed point. The base ring is Noetherian by the Nagata hypothesis. The source of the modification is integral and its map is proper. The file names the maximal ideal, the base spectrum, the closed point and the open complement of the closed point (`puncturedSpectrumOpen`). The module docstring also announces the special fibre, its enumerated components and the punctured spectrum as a scheme, which are not defined in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0B4W](https://stacks.math.columbia.edu/tag/0B4W) | `RationalSingularitySituation` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ResolutionOfSurfaces/RationalSingularities/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 30 declarations of the source file 23 are kept. The 7 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.RationalSingularitySituation.component`, `AlgebraicGeometry.RationalSingularitySituation.component_injective`, `AlgebraicGeometry.RationalSingularitySituation.component_mem_irreducibleComponents`, `AlgebraicGeometry.RationalSingularitySituation.exists_component_eq`, `AlgebraicGeometry.RationalSingularitySituation.puncturedSpectrum`, `AlgebraicGeometry.RationalSingularitySituation.residueField`, `AlgebraicGeometry.RationalSingularitySituation.specialFiber`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
