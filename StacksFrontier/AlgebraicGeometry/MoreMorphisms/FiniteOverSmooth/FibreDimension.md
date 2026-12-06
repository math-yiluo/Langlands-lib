# Finite local dimension at a point of a fibre

Module `StacksFrontier.AlgebraicGeometry.MoreMorphisms.FiniteOverSmooth.FibreDimension`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For f : X → S locally of finite type and x ∈ X, `AlgebraicGeometry.exists_topologicalKrullDimAt_fiber_eq_nat` gives a natural number equal to the local topological Krull dimension of X_{f(x)} at the corresponding point. The fibre is locally of finite type over κ(f(x)); the finite-type affine dimension bound makes the local dimension finite, and the closure of the point supplies a nonempty irreducible closed subset on a neighborhood, making the local dimension nonnegative.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/MoreMorphisms/FiniteOverSmooth/FibreDimension.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
