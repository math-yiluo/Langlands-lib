# Finite presentation of a relatively flat stalk

Module `StacksFrontier.AlgebraicGeometry.Morphisms.Flat.StalkFinitePresentation`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

If `f : X ⟶ S` is locally of finite presentation and `F` is a quasi-coherent `𝒪_X`-module of finite type, `finitePresentation_stalk_of_isFlatOverAt` proves that the stalk `F_x` is a finitely presented `𝒪_{X,x}`-module whenever `F` is flat over `S` at `x`. The elementary étale-neighbourhood theorem (Stacks 05I5, `existsElementaryEtaleNeighborhoodFinitePresentationFlatOver`) gives finite presentation after pulling back to an open `V` of `X ×_S Spec 𝒪_{U,u}`, for an étale neighbourhood `U` of `f x`. `flat_fromSpecStalk_comp_toBase` shows that `Spec 𝒪_{U,u} ⟶ U ⟶ S` is flat, so `V ⟶ X` is flat. The pulled-back stalk is finitely presented, and presentation descends along the faithfully flat local map of stalk rings.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [05I7](https://stacks.math.columbia.edu/tag/05I7) | `finitePresentation_stalk_of_isFlatOverAt` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Morphisms/Flat/StalkFinitePresentation.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
