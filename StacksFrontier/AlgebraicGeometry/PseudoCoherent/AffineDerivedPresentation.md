# Affine presentations of complexes with quasi-coherent cohomology

Module `StacksFrontier.AlgebraicGeometry.PseudoCoherent.AffineDerivedPresentation`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Exact functors of scheme module sheaves that preserve quasi-coherence preserve quasi-coherence of every cohomology sheaf after passage to the derived categories (`isQuasicoherent_homology_mapDerivedCategory`). In particular this holds for restriction along an open immersion (`isQuasicoherent_homology_restrictFunctor_mapDerivedCategory`).

For an affine open U and an object E with quasi-coherent cohomology, `nonempty_iso_derivedTilde_derivedSectionsSpec` presents the restriction of E to U as the associated sheaf of the derived section object on Spec Γ(X,U) (`IsAffineOpen.derivedSectionsSpec`), transported back to U along the affine isomorphism. This uses the derived affine equivalence.

`affineDerivedSectionsPresentation_of_isQuasicoherent_homology` assembles these presentations with the extra hypothesis that the derived sections computed on each such spectrum identify with the unbounded derived sections on U. Under that same hypothesis, for f : X ⟶ S locally of finite type, `derivedSectionsPseudoCoherentComparison'_of_derivedSectionsSpec` gives the three-way relative pseudo-coherence comparison of Tag 09VF. The identification of the two derived section objects is not proved here.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/PseudoCoherent/AffineDerivedPresentation.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
