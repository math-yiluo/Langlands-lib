# Computing derived pullback on a K-flat complex

Module `StacksFrontier.AlgebraicGeometry.Perfect.DerivedStalk.DerivedPullback`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a morphism of ringed spaces `f : X ⟶ Y` and a K-flat cochain complex `K` of `𝒪_Y`-modules (`KFlatDerivedPullback.KFlatComplex Y K`), `Stacks.Cohomology.derivedPullbackIsoPullbackOfKFlat` gives an isomorphism `Lf^*(Q K) ≅ Q(f^* K)` in the derived category of `𝒪_X`-modules, where `Lf^*` is `DerivedAdjunctionOnRingedSpaces.derivedPullback f`, pullback on the right is applied degreewise, and `Q` is the localization functor `DerivedCategory.Q`.

The proof takes the invertibility of the derived pullback comparison at a K-flat complex (`KFlatDerivedPullback.isIso_derivedPullbackComparison_app_of_kFlat`, Stacks Tag 06YJ), stated on the homotopy category, and moves it to `DerivedCategory.Q` by the localization comparisons at both ends. The two derived category models are instance parameters; flatness of `f` is not assumed.

The module docstring also announces the computation of the derived stalk of `Lf^* K` and the K-flatness of stalk complexes, which the file does not contain.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Perfect/DerivedStalk/DerivedPullback.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 3 declarations of the source file 1 are kept. The 2 left out are not needed by the results for which the extract is made: `Stacks.Cohomology.derivedStalkDerivedPullbackIso`, `Stacks.Cohomology.kFlatStalkwise_of_kFlatComplex`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
