# The sheaf graded symmetric algebra of a quasi-coherent module

Module `StacksFrontier.AlgebraicGeometry.ProjBundleSurjection.Bundle`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a quasi-coherent module `E` on a scheme `X`, `symAlgebra E` is its sheaf symmetric algebra viewed as a `SheafGradedAlgebra X`. The abbreviation uses `isQuasicoherentPieces_of_isQuasicoherent` to supply quasi-coherence of all homogeneous pieces. No finite type hypothesis on `E` is required.

The module docstring announces the induced morphism of projective bundles, its compatibility with the base and its closed-immersion property; none of these is in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ProjBundleSurjection/Bundle.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 5 declarations of the source file 1 are kept. The 4 left out are not needed by the results for which the extract is made: `Stacks.AlgebraicGeometry.ProjBundleSurjection.bundleMap`, `Stacks.AlgebraicGeometry.ProjBundleSurjection.bundleMap_comp_toBase`, `Stacks.AlgebraicGeometry.ProjBundleSurjection.isClosedImmersion_bundleMap`, `Stacks.AlgebraicGeometry.ProjBundleSurjection.isPullback_chart_bundleMap`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
