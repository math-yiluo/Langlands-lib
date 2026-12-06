# Cohomology comparison for flat base change between affine bases

Module `StacksFrontier.AlgebraicGeometry.FlatBaseChangeCohomology.AffinePositiveDegree`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a cartesian square `IsPullback p kY iX q` with S and T affine, `q : T ⟶ S` flat and `iX : X ⟶ S` separated and quasi-compact, `nonempty_cohomologyBaseChangeIso` gives, for quasi-coherent F and each n ∈ ℕ, an isomorphism of `Γ(T, ⊤)`-modules `Γ(T, ⊤) ⊗_{Γ(S, ⊤)} Hⁿ(X, F) ≅ Hⁿ(Y, p^* F)`, where Y is the fibre product X ×_S T and cohomology is the right derived functor of global sections.

`exists_finite_affineOpen_cover_inter_of_isAffine` finds a finite affine cover with affine finite intersections using separatedness. `cohomologyBaseChangeIsoOfCover` computes cohomology on this cover and its pullback by Čech complexes. Flat extension of scalars commutes with cohomology (`baseChangeHomologyIso`) and the affine section comparison identifies the Čech complexes after scalar extension. This proves existence of a linear isomorphism, not its agreement with the canonical map. The hypothesis here is separatedness, not only quasi-separatedness.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/FlatBaseChangeCohomology/AffinePositiveDegree.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
