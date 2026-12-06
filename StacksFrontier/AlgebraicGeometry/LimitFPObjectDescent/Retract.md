# Descending a retract of a finite-presentation model

Module `StacksFrontier.AlgebraicGeometry.LimitFPObjectDescent.Retract`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

In the namespace `AlgebraicGeometry.LimitFPObjectDescent`, `finitePresentation_overPullback` says that base change preserves finite presentation of a scheme over a base, and `finitePresentation_of_retract` that a retract, in the over-category, of a scheme of finite presentation is of finite presentation.

`exists_model_of_retract` takes a limit cone over a cofiltered, essentially small diagram of quasi-compact quasi-separated schemes with affine transitions. If X over the limit is a retract, via s and r with s ≫ r = 𝟙 X, of the base change of a scheme Y of finite presentation over a stage, then X is isomorphic to the base change of a scheme of finite presentation over some stage. The retraction defines an idempotent of the base change of Y. Descend this endomorphism to a stage and refine until the idempotence equation holds. Split the idempotent using the equalizer in the over-category, and use stability of finite presentation under retracts. Finite presentation of X is not required as an input. Here finite presentation is the library's own predicate `FinitePresentation`, bundling local finite presentation, quasi-compactness and quasi-separatedness.

The file presents this as the second half of the proof of part (1) of Stacks Project Tag 01ZM, using its parts (2) and (3); the retract argument cites Tag 02FV.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/LimitFPObjectDescent/Retract.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
