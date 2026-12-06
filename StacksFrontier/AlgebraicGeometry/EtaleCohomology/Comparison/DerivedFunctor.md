# Homology and postcomposition comparisons for exact functors

Module `StacksFrontier.AlgebraicGeometry.EtaleCohomology.Comparison.DerivedFunctor`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`complexHomologyIso` identifies the homology of a termwise image with the image of homology, `E.mapHomologicalComplex c ⋙ homologyFunctor i ≅ homologyFunctor i ⋙ E`, for an additive functor E between abelian categories that preserves homology, and any complex shape c. It compares the short complexes computing homology in the given degree. For exact E, `derivedHomologyIso` descends this comparison along the localization to the unbounded derived categories, giving H^i(E K) ≅ E(H^i(K)) there.

`postcompHomotopyIso` takes an additive P : A ⥤ D, an exact T : D ⥤ E and an isomorphism e : P ⋙ T ≅ G, and identifies P on homotopy categories followed by localization and the derived action of T with G on homotopy categories followed by localization. It combines the factorization of the derived action of T through the homotopy category with the comparison induced by e; exactness is imposed on T, not on P.

The two comparisons for right derived functors that the module docstring announces are not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/EtaleCohomology/Comparison/DerivedFunctor.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 5 declarations of the source file 3 are kept. The 2 left out are not needed by the results for which the extract is made: `Stacks.DerivedFunctor.rightDerivedEvaluationIso`, `Stacks.DerivedFunctor.rightDerivedIso`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
