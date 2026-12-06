# Noetherian approximation relative to an open

Module `StacksFrontier.AlgebraicGeometry.Limits.FiniteTypeApproximation.OneAffineOpenStep`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`AlgebraicGeometry.Scheme.FiniteTypeApproximation.nonempty_of_isLimit` extends an inverse system of finite type over Spec ℤ with affine transitions and directed index, whose limit is a quasi-compact open U of a quasi-compact quasi-separated scheme S. The extension gives a reindexed system with limit S and stage opens pulling back along transitions and modeling the prescribed system on U. `isOneAffineOpenStep` handles the union of U with one affine open using the imported construction `exists_finiteTypeApproximation_of_sup_affine`. Applying the finite-affine-cover induction with this step gives the general extension, as an existence statement; the version as data, announced in the module docstring, is not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Limits/FiniteTypeApproximation/OneAffineOpenStep.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 3 declarations of the source file 2 are kept. The 1 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.Scheme.FiniteTypeApproximation.ofIsLimit`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
