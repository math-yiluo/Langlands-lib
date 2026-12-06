# Transporting vanishing to an unbounded derived model

Module `StacksFrontier.AlgebraicGeometry.TopDegreeBaseChange.DerivedModelCrossing`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

In `isZero_homologyFunctor_obj_of_isZero_rightDerivedPlus`, for an additive functor F between abelian categories with enough injectives at the source, let R be an unbounded derived-category functor with a comparison from degreewise F which is invertible on K-injective complexes. If the ith bounded-below right derived functor kills an object M, then the degree-i cohomology of R applied to M in degree zero vanishes. The comparison identifies the two derived models at that bounded-below object. The module docstring also announces the geometric results, the bound on the cohomology of a derived pushforward and the top-degree pullback comparison, which are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/TopDegreeBaseChange/DerivedModelCrossing.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 4 declarations of the source file 1 are kept. The 3 left out are not needed by the results for which the extract is made: `Stacks.AlgebraicGeometry.TopDegreeBaseChange.isLE_derivedPushforward_baseChange`, `Stacks.AlgebraicGeometry.TopDegreeBaseChange.isLE_derivedPushforward_singleFunctor`, `Stacks.AlgebraicGeometry.TopDegreeBaseChange.topDirectImagePullbackIso`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
