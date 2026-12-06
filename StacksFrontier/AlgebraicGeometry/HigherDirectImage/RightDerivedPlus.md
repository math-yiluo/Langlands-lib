# The zeroth and negative bounded-below right derived functors

Module `StacksFrontier.AlgebraicGeometry.HigherDirectImage.RightDerivedPlus`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let F be an additive functor between abelian categories that have derived categories, the source having enough injectives. `Stacks.RightDerivedPlus.isZero_rightDerivedPlus_obj` shows that the bounded-below right derived functors `F.rightDerivedPlus i`, applied to objects placed in degree zero, vanish for i < 0. If F is left exact (preserves finite limits), `rightDerivedPlusZeroIso` is a natural isomorphism from the zeroth right derived functor to F, and `rightDerivedPlusZeroObjIso` is its value at an object. The isomorphism comes from degree-zero cohomology of the derivation unit on complexes concentrated in degree zero, whose target `unitTargetIso` identifies; both results are read off the characterization of left exactness in Tag 05TD.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/HigherDirectImage/RightDerivedPlus.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
