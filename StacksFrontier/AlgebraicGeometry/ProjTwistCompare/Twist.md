# Comparison maps on twisting sheaves under a graded homomorphism

Module `StacksFrontier.AlgebraicGeometry.ProjTwistCompare.Twist`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

A homomorphism ψ from a nonnegatively graded ring A to B defines a morphism from its domain U(ψ) in Proj B to Proj A. For each integer n, `twistMap` compares the pullback of 𝒪(n) along this morphism with the pullback of the twist on Proj B along the open inclusion of U(ψ).

On the fibres at a point of U(ψ), `twistFibreMap` sends a/s to ψ(a)/ψ(s) (`twistFibreMap_mk`). `twistSection` applies it fibre by fibre to sections of 𝒪(n) over an open U of Proj A; the image family is again a family of local fractions because ψ respects degrees and carries allowed denominators to allowed denominators. Linearity over Γ(Proj A, U) is `twistFibreMap_val_app`, which comes from the pointwise formula `val_app` for the induced morphism on structure-sheaf sections. Together these give `twistPushforwardMap`, a morphism from 𝒪(n) on Proj A to the pushforward of the restriction of 𝒪(n) to U(ψ); `twistMap` is its adjunct under the pullback–pushforward adjunction, composed with the identification of restriction along the open inclusion with pullback. `projMapData` packages the morphism of schemes together with these maps in all degrees (structure `ProjMapData`).

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [01MY](https://stacks.math.columbia.edu/tag/01MY) | `projMapData` | the morphism and the maps on all twists |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ProjTwistCompare/Twist.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 26 declarations of the source file 24 are kept. The 2 left out are not needed by the results for which the extract is made: `Stacks.AlgebraicGeometry.ProjTwistCompare.liftPt_val`, `Stacks.AlgebraicGeometry.ProjTwistCompare.projMapData_hom`.
- 1 command that is not a declaration is left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
