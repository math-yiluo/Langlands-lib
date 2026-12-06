# Restriction on the derived category of a ringed space

Module `StacksFrontier.AlgebraicGeometry.PseudoCoherent.DerivedRestrict`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For an open U in a ringed space X, `derivedRestrictModules` is the unbounded derived restriction D(𝒪_X) → D(𝒪_{X|U}), defined as `(restrictModules X U).mapDerivedCategory`. Since ordinary restriction is exact it preserves quasi-isomorphisms when applied degreewise, so it induces a functor by localization. `derivedRestrictModulesFactors` is the resulting natural isomorphism Q_X(−)|_U ≅ Q_U((−)|_U), where the restriction inside Q_U is degreewise on cochain complexes. `derivedRestrictModulesObjQIso` evaluates this comparison at any complex K, with its restriction written as `restrictComplex`. There is no boundedness or resolution hypothesis.

The module docstring also announces that this functor commutes with shifts, is triangulated and a right derived functor of restriction, and a form of Tag 08CC part (1) phrased through it; these results are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/PseudoCoherent/DerivedRestrict.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 9 declarations of the source file 3 are kept. The 6 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.RingedSpace.commShift_derivedRestrictModules`, `AlgebraicGeometry.RingedSpace.exactFunctor_restrictModules`, `AlgebraicGeometry.RingedSpace.isPseudoCoherentFrom_of_local_derivedRestrict`, `AlgebraicGeometry.RingedSpace.isRightDerivedFunctor_derivedRestrictModules`, `AlgebraicGeometry.RingedSpace.isTriangulated_derivedRestrictModules`, `AlgebraicGeometry.RingedSpace.map_distinguished_derivedRestrictModules`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
