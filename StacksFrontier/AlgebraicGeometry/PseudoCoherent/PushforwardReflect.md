# Reflecting zero objects and finite type along a closed embedding

Module `StacksFrontier.AlgebraicGeometry.PseudoCoherent.PushforwardReflect`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let i : Z → X be a morphism of ringed spaces. `subsingleton_sections_of_isZero` says that a zero module has trivial sections over every open. If the underlying map of i is inducing, every open of Z is an inverse image, so `isZero_of_isZero_pushforwardOXMod` shows that i_* reflects zero objects. For a closed embedding, i_* is right exact, and `epi_of_epi_map_pushforwardOXMod` shows through cokernels that it reflects epimorphisms.

`final_opensMap` (finality of the inverse-image functor on opens) gives `pullbackOXModStructureModuleIso`, i^*𝒪_X ≅ 𝒪_Z, and hence `pullbackOXModFiniteFreeIso`, i^*(𝒪_X^{⊕n}) ≅ 𝒪_Z^{⊕n}. By the adjunction i^* ⊣ i_*, `exists_epi_finiteFree_of_epi_pushforward` turns an epimorphism 𝒪_X^{⊕n} → i_*𝒢 into an epimorphism 𝒪_Z^{⊕n} → 𝒢, at a closed embedding. With restriction to opens this proves `isFiniteType_of_isFiniteType_pushforward`: 𝒢 is of finite type if i_*𝒢 is.

At a closed embedding, exactness gives `homologyPushforwardComplexIso`, Hʲ(i_*𝒦) ≅ i_*Hʲ(𝒦) for a complex 𝒦, and `homologyDerivedPushforwardOXModIso`, Hʲ(Ri_*E) ≅ i_*Hʲ(E) for E in D(𝒪_Z). Consequently `isZero_homology_of_isZero_homology_derivedPushforward` reflects vanishing of cohomology, and `isFiniteType_homology_of_isPseudoCoherentFrom_derivedPushforward` shows: if Ri_*E is m-pseudo-coherent and E has no cohomology above some p ≥ m, then Hᵖ(E) is of finite type (Stacks 08DN part (1) on X, brought down to Z).

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/PseudoCoherent/PushforwardReflect.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
