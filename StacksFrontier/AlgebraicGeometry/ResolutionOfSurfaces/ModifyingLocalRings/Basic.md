# Finite presentation away from a family of closed points

Module `StacksFrontier.AlgebraicGeometry.ResolutionOfSurfaces.ModifyingLocalRings.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`FinitePresentationAwayPointsSituation` specifies a scheme S, a finite indexed family of distinct closed points, and quasi-compactness of the inclusion of their open complement `rangeComplementOfClosedPoints` (the complement of the range of the family). `FinitePresentationAway` is the full subcategory of schemes over S whose structure morphisms have finite presentation and become isomorphisms after base change to a specified open.

At each selected point the file defines the spectrum of its local ring and the punctured open complementary to its closed point. These are the objects for the comparison near finitely many closed points in Tag 0BFU; no functor or equivalence of categories is constructed. The module docstring also announces the base-change functor to the local categories, which is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ResolutionOfSurfaces/ModifyingLocalRings/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 23 declarations of the source file 15 are kept. The 8 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.BaseChangeFunctor`, `AlgebraicGeometry.BaseChangeFunctor.ctorIdx`, `AlgebraicGeometry.BaseChangeFunctor.functor`, `AlgebraicGeometry.BaseChangeFunctor.mk`, `AlgebraicGeometry.BaseChangeFunctor.pullbackIso`, `AlgebraicGeometry.FinitePresentationAwayPointsSituation.globalCategory`, `AlgebraicGeometry.FinitePresentationAwayPointsSituation.localCategory`, `AlgebraicGeometry.finitePresentationAwayPointsBaseChange`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
