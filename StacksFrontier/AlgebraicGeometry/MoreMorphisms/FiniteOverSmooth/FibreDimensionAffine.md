# Local fibre dimension on affine charts

Module `StacksFrontier.AlgebraicGeometry.MoreMorphisms.FiniteOverSmooth.FibreDimensionAffine`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let f : X → S and choose affine opens V in X and U in S with x in V and V mapping into U. The theorem `topologicalKrullDimAt_fiber_asFiber_eq_relativeDimensionAt` identifies the local Krull dimension at x in the fibre through x with the relative dimension of Γ(S,U) → Γ(X,V) at the prime of x. It replaces the scheme-theoretic fibre by the topological fibre, restricts to the affine chart, and identifies the result, through V ≃ Spec Γ(X,V), with the set of primes of Γ(X,V) contracting to the prime of f(x), on which the relative dimension is defined; the local dimension is unchanged under open embeddings. The companion lemma `relativeDimensionAt_appLE_eq_of_fiber_dim` transports an assigned numerical dimension across this equality.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/MoreMorphisms/FiniteOverSmooth/FibreDimensionAffine.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
