# Derived pushforward of selected twists on projective space

Module `StacksFrontier.AlgebraicGeometry.Duality.ProjectiveSpace.DerivedPushforwardTwist`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For any scheme morphism f, `nonempty_homology_derivedPushforward_iso_rightDerived` identifies degree-q cohomology of Rf_*(M[0]), for q ≥ 0, with the q-th individual right derived functor on M. The negative degrees vanish by `isZero_homology_derivedPushforward_of_neg`. The comparison works for the supplied derived-category models.

Let f : ℙⁿ_S → S with n ≥ 1. The file transports the individual cohomology computations for projective twists to the total derived pushforward:

- `isZero_derivedPushforward_twistOver`: Rf_*(𝒪(d)[0]) is zero for −n ≤ d < 0.
- `nonempty_derivedPushforward_dualizingTwist_iso`: Rf_*(𝒪(−n−1)[0]) is isomorphic to the structure sheaf placed in degree n.
- `nonempty_derivedPushforward_twistOver_zero_iso`: Rf_*(𝒪[0]) is isomorphic to the structure sheaf placed in degree zero.

In the last two cases the proof combines the single nonzero cohomology identification with vanishing in all other degrees and the standard truncations of the derived category. The isomorphism statements assert existence, not a specified morphism or a full duality theorem.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Duality/ProjectiveSpace/DerivedPushforwardTwist.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
