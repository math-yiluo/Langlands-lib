# Rational-point avoidance for a sheaf of graded algebras

Module `StacksFrontier.AlgebraicGeometry.Variety.Projective.SheafGradedRationalPoint`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For an ℕ-graded ring 𝒜 and a ring map `γ : k →+* 𝒜 0` from a field, `degreeOneSMul` and `degreeOneModule` make `𝒜 1` a k-module with c • v = γ(c)·v (`coe_degreeOneModule_smul`).

For a sheaf of graded algebras A on Spec k, `gamma A : k →+* 𝒜 0`, with 𝒜 the grading of the global sections, is the inverse of `Scheme.ΓSpecIso` followed by the structure map of A and the projection to degree zero. `toSpecBase_gamma_eq` identifies the morphism `toSpecBase` built from `gamma A` with `projInclusionToOpen A ⊤ hS ≫ ⊤.ι`, where `hS` says that ⊤ is affine. `isUnit_of_ne_zero`: a nonzero global function on Spec k is a unit.

`exists_mem_degreeOne_forall_notMem`: let k be infinite, assume `hS`, that r ↦ r • 1 from global functions on Spec k into the degree-zero global sections of A is bijective (`hbij`), and that the global sections are generated in degree one over degree zero (`hgen`). If τ is a section of `projInclusionToOpen A ⊤ hS ≫ ⊤.ι` whose image is q, and q differs from each of finitely many points qⱼ of Proj 𝒜, then some v ∈ 𝒜 1 lies in the prime of q and in none of the primes of the qⱼ. The proof applies `Stacks.GradedRationalPoint.exists_mem_degreeOne_forall_notMem` with `gamma A`, using `hbij` and `isUnit_of_ne_zero` to see that nonzero degree-zero elements are units and `hgen` to see that the degree-one charts cover Proj.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Variety/Projective/SheafGradedRationalPoint.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
