# Pseudo-coherence of a finite morphism

Module `StacksFrontier.AlgebraicGeometry.MoreMorphisms.PseudoCoherentMorphism.FiniteMorphism`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For finite f : X → S, `AlgebraicGeometry.pseudoCoherent_iff_isPseudoCoherent_pushforward_unit` equates pseudo-coherence of f with pseudo-coherence of f_*𝒪_X in degree zero on S. Degree by degree, the relative pseudo-coherence of 𝒪_X over S transports under finite derived pushforward, and the relative condition for the identity of S is the absolute condition. Since f is affine, the quasi-coherent structure sheaf in degree zero is acyclic for pushforward, so Rf_*𝒪_X agrees with f_*𝒪_X in degree zero.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0AVX](https://stacks.math.columbia.edu/tag/0AVX) | `pseudoCoherent_iff_isPseudoCoherent_pushforward_unit` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/MoreMorphisms/PseudoCoherentMorphism/FiniteMorphism.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
