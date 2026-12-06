# Bounded quasi-coherent cohomology of affine derived internal Hom

Module `StacksFrontier.AlgebraicGeometry.Duality.DerivedTilde.AffinePseudoCoherentHomQuasicoherent`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a commutative ring R, `isQuasicoherent_homology_tildeDerived` shows that the derived associated sheaf of an object of D(R) has quasi-coherent cohomology, since the associated-sheaf functor is exact. The derived categories are those of the model `HasDerivedCategory.standard`, a local instance of the file.

For K, L ∈ D(R), K pseudo-coherent and L bounded below, the other three results take the sheafification instances `HasSheafify` and `WEqualsLocallyBijective` for abelian groups on Spec R as typeclass arguments. `isQuasicoherent_homology_affinePseudoCoherentDerivedSheafHom` deduces quasi-coherence of the cohomology of R𝓗om(K̃, L̃) using its identification `affinePseudoCoherentDerivedSheafHomIso` with the associated sheaf of RHom_R(K, L). `isBoundedBelow_affinePseudoCoherentDerivedSheafHom` uses a bounded-above source with finite free, hence projective, terms and a bounded-below target to bound the ordinary Hom complex below, then transports the bound via the same comparison. `derivedCategoryBPlus_affinePseudoCoherentDerivedSheafHom` combines bounded-below cohomology and quasi-coherence into membership in D⁺_QCoh(𝒪_{Spec R}). No two-sided boundedness is asserted.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Duality/DerivedTilde/AffinePseudoCoherentHomQuasicoherent.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
