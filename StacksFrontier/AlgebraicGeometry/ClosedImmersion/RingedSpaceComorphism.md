# Closed immersions of schemes as morphisms of ringed spaces

Module `StacksFrontier.AlgebraicGeometry.ClosedImmersion.RingedSpaceComorphism`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a closed immersion of schemes `i : Z → X`, `isClosedEmbedding_base_toShHom` says that the underlying morphism of presheafed spaces has a closed-embedding base map, and `isLocallySurjective_c_toShHom` that the comorphism `𝒪_X → i_*𝒪_Z` is locally surjective. Local surjectivity is checked on stalks. On the image, it follows from the surjectivity of the scheme stalk maps and the pushforward stalk comparison for an inducing map. Off the image, the target stalk is the zero ring because the image is closed.

As a map of sheaves of `𝒪_X`-modules the comorphism is consequently an epimorphism (`epi_unitToPushforwardObjUnit_structureSheafHom`). These results do not address local generation of its kernel or pointwise surjectivity on sections over arbitrary opens.

## References

Tag 0E2K and Tag 00AE.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ClosedImmersion/RingedSpaceComorphism.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
