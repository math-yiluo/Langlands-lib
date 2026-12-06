# Affine detection of relative pseudo-coherence via derived sections

Module `StacksFrontier.AlgebraicGeometry.PseudoCoherent.DerivedSectionsLocality`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a scheme X and E in D(𝒪_X), `AffineDerivedSectionsPresentation E` asks that on each affine open U of X the restriction E|_U be isomorphic, through `IsAffineOpen.isoSpec`, to the complex of quasi-coherent sheaves attached to an object K of D(Γ(X, U)) with K ≅ RΓ(U, E), the unbounded derived sections.

For f : X → S locally of finite type and affine opens U ⊆ f⁻¹V, `AffineDerivedSectionsPresentation.isPseudoCoherentFromOnAffinePair_iff` says that, given such a presentation, the local condition of Stacks 09UI for E at (U, V) holds if and only if RΓ(U, E) is m-pseudo-coherent relative to Γ(S, V). If moreover all cohomology sheaves of E are quasi-coherent, `derivedSectionsPseudoCoherentComparison'_of_affinePresentation` proves the three conditions of `DerivedSectionsPseudoCoherentComparison'` equivalent (Stacks 09VF): E is m-pseudo-coherent relative to S; the derived-sections condition holds on some affine open cover of S and affine open covers of the preimages; it holds on every compatible affine pair. The proof combines the pairwise equivalence with the description of relative pseudo-coherence through all affine pairs. The presentation is a hypothesis; the file does not show that it exists.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/PseudoCoherent/DerivedSectionsLocality.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
