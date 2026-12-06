# Derived internal Hom of pseudo-coherent sheaf complexes on an affine scheme

Module `StacksFrontier.AlgebraicGeometry.Duality.DerivedTilde.AffineSheafPseudoCoherentHomQuasicoherent`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For X = Spec R, let E ∈ D(𝒪_X) be pseudo-coherent; the derived categories are those of the model `HasDerivedCategory.standard`, a local instance of high priority in the file. `derivedCategoryBPlus_affineDerivedSheafHom_of_isPseudoCoherent` proves that R𝓗om(E, L̃) is bounded below with quasi-coherent cohomology, that is lies in D⁺_QCoh(𝒪_X), when L ∈ D(R) is bounded below. Pseudo-coherence gives quasi-coherent cohomology for E; then the affine comparison presents it as K̃, and pseudo-coherence of K follows from the affine pseudo-coherence equivalence. Apply the module-complex internal Hom result and transport along the presenting isomorphism.

`derivedCategoryBPlus_affineDerivedSheafHom_of_isPseudoCoherent_of_derivedCategoryBPlus` lets the second argument be any F ∈ D⁺_QCoh(𝒪_X), by choosing a bounded-below module model whose derived associated sheaf is F. The output is bounded below and quasi-coherent in cohomology, not necessarily bounded above or pseudo-coherent.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Duality/DerivedTilde/AffineSheafPseudoCoherentHomQuasicoherent.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
