# Affineness of the Segre charts

Module `StacksFrontier.AlgebraicGeometry.Segre.ChartAffine`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

In a fiber product over an affine scheme, the intersection of the preimages of affine opens of the two factors is affine (`Stacks.AlgebraicGeometry.isAffineOpen_pullback_inf`): it is the range of the open immersion from the fiber product of those opens. Standard coordinate opens in integral projective space are affine (`isAffineOpen_basicOpen_X`), and each Segre nonvanishing chart is such an intersection of their preimages (`isAffineOpen_nonvanishingChart_segreSections`). Thus surjectivity of every Segre chart ring map suffices for `Mono (segreMorphism n m)` (`mono_segreMorphism_of_chartHom_surjective`), with affineness no longer a separate hypothesis. The module docstring also announces the resulting statement `HasSegreMonoZ`; it is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Segre/ChartAffine.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 5 declarations of the source file 4 are kept. The 1 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.Segre.hasSegreMonoZ_of_chartHom_surjective`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
