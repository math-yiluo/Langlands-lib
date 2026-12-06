# Relative very ampleness implies relative ampleness

Module `StacksFrontier.AlgebraicGeometry.RelativeAmple.VeryAmple`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `f : X → S` be a quasi-compact morphism of schemes and L an invertible `𝒪_X`-module. Assume `Stacks.Tag01VMVeryAmple.IsRelativelyVeryAmple`, namely an immersion over S into the projective bundle of a quasi-coherent `𝒪_S`-module, identifying L with the pullback of its `𝒪(1)`. Then `Stacks.RelativeAmple.isRelativelyAmple_of_isRelativelyVeryAmple` gives relative ampleness: L is ample after restriction to `f⁻¹(V)` for every affine open `V ⊆ S`, with f quasi-compact. The proof supplies the basis of affine nonvanishing opens for the degree-one twist on the relevant Proj charts, via `Stacks.AlgebraicGeometry.ProjTwistPowers.projOneBasisClause`, to the very-ample immersion criterion.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [01VN](https://stacks.math.columbia.edu/tag/01VN) | `isRelativelyAmple_of_isRelativelyVeryAmple` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/RelativeAmple/VeryAmple.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
