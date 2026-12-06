# Dimension and global functions under extension of the ground field

Module `StacksFrontier.AlgebraicGeometry.Curves.GenusCurve.BaseChange`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

The theorem `topologicalKrullDim_baseChange` preserves topological Krull dimension under field extension for a scheme locally of finite type over its field. The unique fibre of a scheme over a field is isomorphic to the scheme itself. Local dimension at corresponding points is therefore preserved by the fibre dimension theorem, and surjectivity of the base-change projection gives equality of the suprema of local dimensions.

If the scheme is proper and the canonical map from the base field to its global functions is an isomorphism, `isIso_globalSections_baseChange` gives the same assertion after extension. Properness supplies quasi-compactness and quasi-separatedness of the source over the field, and flatness of the field extension makes the global-sections square a pushout; pushing out the original isomorphism gives the new one. The instance `isIso_globalSections_pullback` gives the same for the chosen pullback. The module docstring also announces invariance of the genus, which is not proved in this file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0BY9](https://stacks.math.columbia.edu/tag/0BY9) | `topologicalKrullDim_baseChange` | dimension |
| [0BY9](https://stacks.math.columbia.edu/tag/0BY9) | `isIso_globalSections_baseChange` | global sections |
| [0BY9](https://stacks.math.columbia.edu/tag/0BY9) | `AlgebraicGeometry.IsProper.isStableUnderBaseChange` | properness |
| [0BY8](https://stacks.math.columbia.edu/tag/0BY8) | `AlgebraicGeometry.genus_eq_finrank_structureSheafCohomology` | genus as first cohomology |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Curves/GenusCurve/BaseChange.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 7 declarations of the source file 6 are kept. The 1 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.genus_baseChange`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
