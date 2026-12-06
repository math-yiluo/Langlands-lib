# Affine opens in a cartesian square of schemes

Module `StacksFrontier.AlgebraicGeometry.Pullback.AffineOpens`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

In a cartesian square `X′ ≅ X ×_S S′`, choose affine opens `V ⊆ S, U ⊆ X, V′ ⊆ S′` with `U, V′` mapping into V. Let `U′ ⊆ X′` be the intersection of their two inverse images. `IsAffineOpen.inf_preimage_of_isPullback` shows that U′ is affine; the restricted square presents it as a fibre product of affine schemes. `isPushout_appLE_of_isPullback` gives the corresponding pushout of section rings by applying global sections to that restricted square and identifying sections on each open with its global sections as a scheme.

`algebra_isPushout_appLE_of_isPullback` expresses the same pushout as the tensor product over `Γ(V, 𝒪_S)`, given the two scalar towers and agreement of the algebra maps with the four specified section maps.

The module docstring also announces that such opens `U′` cover `X′`; that result is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Pullback/AffineOpens.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 5 declarations of the source file 4 are kept. The 1 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.isOpenCover_inf_preimage`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
