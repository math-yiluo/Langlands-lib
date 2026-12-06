# The structure sheaf of a locally Noetherian scheme is coherent

Module `StacksFrontier.AlgebraicGeometry.Cohomology.LocallyNoetherian.Coherent`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `X` be a locally Noetherian scheme. The instance `structureSheaf_isCoherent` makes the unit sheaf of `𝒪_X`-modules, `SheafOfModules.unit X.ringCatSheaf`, coherent, by applying `isCoherent_unit`. No quasi-compactness of `X` is required.

The module docstring also announces the equivalence of five conditions for coherence and coherence of finite locally free modules; they are not in this file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [01XZ](https://stacks.math.columbia.edu/tag/01XZ) | `structureSheaf_isCoherent` | the structure sheaf is coherent |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Cohomology/LocallyNoetherian/Coherent.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 3 declarations of the source file 1 are kept. The 2 left out are not needed by the results for which the extract is made: `Stacks.AlgebraicGeometry.CoherentTFAE.coherent_tfae`, `Stacks.AlgebraicGeometry.CoherentTFAE.isCoherent_of_isFiniteLocallyFree`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
