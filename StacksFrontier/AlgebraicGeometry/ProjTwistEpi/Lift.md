# Lifting homogeneous numerators and denominators

Module `StacksFrontier.AlgebraicGeometry.ProjTwistEpi.Lift`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

A graded map ψ of ℕ-graded commutative rings in one universe that is surjective in degrees at least N can be used to lift representatives of sections of a twist.

In `exists_lift_twistGrading`, b lies in the k-th piece of the n-shifted target grading, s has degree k, and g is homogeneous of positive degree m. The theorem gives j and K and lifts β and t of b·gʲ and s·gʲ, with β in the K-th shifted piece and t of degree K.

The proof takes j = N and K = k + Nm. If k + n is nonnegative, both resulting degrees reach N. If k + n is negative, b vanishes and is lifted by zero.

The theorem concerns homogeneous elements. Interpreting the two target pairs as the same fraction requires g to be invertible in the localization. The file cites Stacks Project Tag 01N0.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ProjTwistEpi/Lift.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
