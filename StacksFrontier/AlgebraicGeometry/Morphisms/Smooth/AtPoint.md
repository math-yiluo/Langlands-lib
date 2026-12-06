# Affine and pointwise criteria for smoothness

Module `StacksFrontier.AlgebraicGeometry.Morphisms.Smooth.AtPoint`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

The predicate `InfinitesimalLifting.SmoothAt f x`, defined in an imported file, asks for an open neighbourhood of x on which the restricted morphism is smooth. For `f : X ⟶ S`, `InfinitesimalLifting.smoothAt_iff_exists_affine` characterizes smoothness at `x ∈ X` by affine opens `U ∋ x` and `V ⊆ S` with `U ⊆ f⁻¹V` and a smooth section-ring homomorphism `𝒪_S(V) → 𝒪_X(U)`. A smooth restriction admits affine charts of this form; conversely the affine criterion gives a smooth restricted morphism, which stays smooth after composing with the open immersion of V.

`InfinitesimalLifting.smooth_iff_forall_smoothAt` and `smooth_of_forall_smoothAt` globalize the condition: the witnessing neighbourhoods cover X, and smoothness is local on the source. No criterion over a prescribed target affine open with a standard smooth presentation is asserted here.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [01V5](https://stacks.math.columbia.edu/tag/01V5) | `InfinitesimalLifting.SmoothAt` | smooth_at_point |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | IV 17.3.7 | `smooth_iff_forall_smoothAt` | partial |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Morphisms/Smooth/AtPoint.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 7 declarations of the source file 4 are kept. The 3 left out are not needed by the results for which the extract is made: `InfinitesimalLifting.exists_isAffineOpen_smooth_appLE_of_smoothAt`, `InfinitesimalLifting.isIso_ι_appLE`, `InfinitesimalLifting.smoothAt_iff_exists_affine_isStandardSmooth`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
