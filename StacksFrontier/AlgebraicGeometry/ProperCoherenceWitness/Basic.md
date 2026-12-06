# Reducing proper direct-image coherence to generic witness sheaves

Module `StacksFrontier.AlgebraicGeometry.ProperCoherenceWitness.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a short exact sequence 0 → F₁ → F₂ → F₃ → 0 of modules on X and any morphism f : X → S, `forall_isCoherent_higherDirectImage_twoOutOfThree` gives coherence of all higher direct images of any one of the three sheaves if those of the other two are coherent in every degree. The middle position is imported; the outer ones, `isCoherent_higherDirectImage_X₃_of_shortExact` and `isCoherent_higherDirectImage_X₁_of_shortExact`, apply the five-term criterion for coherence (Tag 02MO (2)) to windows of the long exact sequence of higher direct images, in degree zero for F₁ using that f_* F₁ → f_* F₂ is a monomorphism.

`HasGenericCoherentWitness` asks for a witness sheaf for every integral closed subscheme in the source of a proper map to an affine locally Noetherian scheme. The sheaf is coherent with support equal to the given subscheme, its stalk at a generic point ξ of the subscheme is killed by the maximal ideal and has length one, and all its higher direct images are coherent.

The generic-stalk dévissage theorem (Tag 01YI), applied with the vanishing of the higher direct images of the zero module and the two-out-of-three condition, gives the direct-image coherence assertion for every coherent sheaf from this witness hypothesis; `isCoherent_higherDirectImage_of_genericWitness` does this for one proper morphism from the witnesses for that morphism. The file derives both the affine-base and unrestricted-base forms of Tag 02O5 (`higherDirectImageIsCoherentOverAffineBase_of_genericWitness`, `higherDirectImageIsCoherent_of_genericWitness`) and the corresponding base-module finiteness of cohomology over an affine base (Tag 02O6, `moduleFinite_cohomology_of_genericWitness`), conditional on those witnesses.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ProperCoherenceWitness/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
