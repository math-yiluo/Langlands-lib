# The section defined by a homogeneous element

Module `StacksFrontier.AlgebraicGeometry.ProjTwistSection.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For an ℕ-graded commutative ring S, `Stacks.ProjTwistSection.twistingModule` is 𝒪_{Proj S}(d) as a module on the scheme. `homogeneousSection` associates to f ∈ S_d the global section represented by f/1. For f ∈ S_1, `homogeneousSection_eval_eq_trivializingSection` identifies its restriction to each open contained in D₊(f) with the trivializing section there (Stacks Tag 01MS) by equality of the fractions at all points. Accordingly `degreeOneGenerator` gives a local frame on D₊(f), so multiplication by it is bijective on sections on every smaller open.

Assuming 𝒪(1) is invertible on Proj S, `basicOpen_le_nonvanishingOpen_homogeneousSection` places D₊(f) inside the nonvanishing open of this section: in the frame its coefficient is the unit 1. This conclusion is an inclusion.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ProjTwistSection/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
