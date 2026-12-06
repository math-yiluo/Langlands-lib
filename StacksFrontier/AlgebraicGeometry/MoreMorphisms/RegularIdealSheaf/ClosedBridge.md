# Quasi-regularity of a closed immersion read on the ambient scheme

Module `StacksFrontier.AlgebraicGeometry.MoreMorphisms.RegularIdealSheaf.ClosedBridge`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let i : Z → X be a closed immersion. If the defining ideal sheaf on all of X is quasi-regular, `isQuasiRegularImmersion_of_isQuasiRegularIdealSheaf` proves that i is a quasi-regular immersion. The immersion predicate reads the defining ideal of the closed factor on the open `i.coborderRange`, not directly on all of X.

The proof restricts generators around each point of the support to an affine open of the coborder range. The restriction map is flat, so quasi-regularity of these generators passes to the smaller affine open. The theorem goes from the quasi-regularity of the ideal sheaf on X to the immersion condition. The module docstring also lists the version for regular ideal sheaves and regular immersions; it is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/MoreMorphisms/RegularIdealSheaf/ClosedBridge.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 3 declarations of the source file 2 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.AlgebraicGeometry.isRegularImmersion_of_isRegularIdealSheaf`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
