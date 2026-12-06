# Syntomic morphisms are flat and locally of finite presentation

Module `StacksFrontier.AlgebraicGeometry.Morphisms.Syntomic.Properties`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Every syntomic morphism is locally of finite presentation (`AlgebraicGeometry.locallyOfFinitePresentation`) and flat (`AlgebraicGeometry.flat`); syntomicity enters as an explicit hypothesis. The defining syntomic algebra condition on affine charts implies flatness and finite presentation of the section-ring maps, and the corresponding geometric properties can be checked on such charts. The module docstring also announces universal openness of syntomic morphisms; the file does not hold that result.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [01UK](https://stacks.math.columbia.edu/tag/01UK) | `locallyOfFinitePresentation` |  |
| [01UL](https://stacks.math.columbia.edu/tag/01UL) | `flat` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Morphisms/Syntomic/Properties.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 3 declarations of the source file 2 are kept. The 1 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.universallyOpen_of_syntomic`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
