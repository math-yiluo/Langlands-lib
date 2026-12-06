# The morphism K ⊗^L RSheafHom(M, L) → RSheafHom(M, K ⊗^L L) at a strictly perfect M

Module `StacksFrontier.Topology.Sheaves.Cohomology.InternalHom.DerivedTensorHomDiagonalStrictlyPerfect`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let X be a ringed site with structure sheaf 𝒪 (`RingedSite.{u, u, u}`), with sheafification of abelian sheaves, `WEqualsLocallyBijective`, and an additive tensor product of 𝒪-modules with total tensor complexes. `isIso_derivedTensorHomDiagonal_of_isFiniteFreeSummand` proves: if M ≅ Q(N) for a complex N with finitely many nonzero terms, each a direct summand of a finite free 𝒪-module, then for all K and L the morphism `derivedTensorHomDiagonal X K L M` : K ⊗^L RSheafHom(M, L) → RSheafHom(M, K ⊗^L L) of Tag 0BYS is an isomorphism.

The proof applies `isIso_derivedTensorHomDiagonal_iff_quasiIso_tensorHomInterchange_of_isFiniteFreeSummand` at the chosen models of K and L, which reduces the claim to the interchange map of Tag 0BYR being a quasi-isomorphism, and that is `tensorHomInterchange_quasiIso_of_isFiniteFreeSummand`. The hypothesis is global: Tag 0ATN, part (1), asks only that M be perfect, which is a local condition on the site.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/Cohomology/InternalHom/DerivedTensorHomDiagonalStrictlyPerfect.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
