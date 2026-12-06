# Line bundles and generation under a field extension of a proper curve

Module `StacksFrontier.AlgebraicGeometry.Curves.VanishingResults.SituationBaseChangeTwist`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

In the standing proper dimension-one situation over k, `baseChangeProj` is the first projection X_K → X for a field K in the same universe with an `Algebra k K` instance. An invertible module pulls back to an invertible module (`isInvertible_pullback_baseChangeProj`), relative very ampleness pulls back (`isRelativelyVeryAmple_baseChange`), and `invertibleCurveDegree_baseChange` preserves its degree. These apply the pullback, very-ampleness and degree comparisons to the field-extension square. For a quasi-coherent F, `nonempty_generatingSections_pullback_baseChangeProj_iff` identifies global generation before and after extension, using faithful flatness of a field extension and quasi-compactness and quasi-separatedness of the proper structure map.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Curves/VanishingResults/SituationBaseChangeTwist.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
