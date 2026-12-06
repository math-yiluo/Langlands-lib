# Stalks of a direct image off a closed embedding

Module `StacksFrontier.AlgebraicGeometry.Perfect.DerivedStalk.ClosedImmersionPushforward`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `i : Z ⟶ X` be a morphism of ringed spaces whose underlying map is a closed embedding, `M` a sheaf of `𝒪_Z`-modules and `x` a point of `X` outside the image of `i`. `Stacks.ClosedImmersion.isZero_stalk_modulePushforward_of_notMemRange` (Stacks Tag 00AE for sheaves of modules) proves that the stalk `(i_* M)_x` is a zero object of `ModuleCat 𝒪_{X,x}`.

The stalk of a sheaf of modules is zero exactly when the stalk of its underlying presheaf of abelian groups is; that stalk is terminal by `ClosedImmersionSheaves.isTerminalStalkPushforwardOfNotMemRange`, and a terminal object of `AddCommGrpCat` is zero.

The module docstring also announces the identification of `Ri_*` with the functor induced by `i_*` on derived categories and the vanishing of derived stalks off the image, which the file does not contain.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Perfect/DerivedStalk/ClosedImmersionPushforward.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 5 declarations of the source file 1 are kept. The 4 left out are not needed by the results for which the extract is made: `Stacks.ClosedImmersion.derivedPushforwardIsoMapDerivedCategory`, `Stacks.ClosedImmersion.derivedPushforwardIsoMapDerivedCategoryOfSchemes`, `Stacks.ClosedImmersion.isZero_derivedStalk_derivedPushforward_of_notMemRange`, `Stacks.ClosedImmersion.isZero_derivedStalk_mapDerivedCategory_of_notMemRange`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
