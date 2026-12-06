# Frobenius reconstruction for finite torsion-free algebras

Module `StacksFrontier.AlgebraicGeometry.ResolutionOfSurfaces.Boundedness.InseparableFrobeniusReconstruction`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a finite module over a domain A, `exists_linearIndependent_forall_smul_mem_span` chooses a finite linearly independent family spanning after denominators are allowed: every element has a nonzero multiple in its span. The proof maximizes the size of an independent family using the finite generating set as a bound; adjoining an element not satisfying the claim would increase that size.

If B is a finite torsion-free A-algebra and a domain, A has prime characteristic p, and ρ : B → A lifts p-th powers (`algebraMap A B (ρ s) = s ^ p`), `exists_smul_eq_sum_frobenius` assumes an additive θ : A → A with θ(aᵖ z) = a θ(z) and θ(1) ≠ 0. It finds c ≠ 0 in A and finite families bᵢ, βᵢ ∈ B satisfying

  c • s = ∑ᵢ θ(ρ(bᵢ) ρ(s)) • βᵢ  for all s ∈ B.

The map s ↦ θ(ρ(s)) is A-linear, and the pairing it defines has nonsingular Gram matrix on the chosen family: an element u of its radical would pair to zero with uᵖ⁻¹, while θ(ρ(uᵖ)) = ρ(u) θ(1) ≠ 0 for u ≠ 0. The adjugate gives reconstruction with one common scalar c, the Gram determinant. This gives an identity on the algebra, not yet an annihilation result on a scheme.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ResolutionOfSurfaces/Boundedness/InseparableFrobeniusReconstruction.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
