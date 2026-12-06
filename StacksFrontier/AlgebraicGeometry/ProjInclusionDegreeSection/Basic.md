# Restriction of homogeneous degree sections under relative Proj

Module `StacksFrontier.AlgebraicGeometry.ProjInclusionDegreeSection.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let A be a sheaf of graded algebras on a scheme S, and U ⊆ V affine opens. For c homogeneous of degree k ∈ ℕ in the graded ring of sections over V, `projInclusionTwistMap_degreeSection` shows that the comparison map `projInclusionTwistMap` on the k-th twist sends the pullback of the global section of 𝒪(k) on `Proj Γ(V, A)` attached to c to the global section of 𝒪(k) on `Proj Γ(U, A)` attached to the restriction of c.

`factor₃_degreeSection` applies the homogeneous-section formula for the graded restriction map and naturality of pullback on global sections. `head_degreeSection` and `tail_degreeSection` track the section through the two halves of the six-factor comparison using pullback congruence, composition, and identity. `composite_degreeSection` combines the formulas. This statement is on global sections coming from homogeneous elements over V; it is not a formula on all local generators or a cocycle identity for triple inclusions.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ProjInclusionDegreeSection/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
