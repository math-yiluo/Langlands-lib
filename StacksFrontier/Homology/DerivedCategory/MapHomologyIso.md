# Exact functors commute with cohomology

Module `StacksFrontier.Homology.DerivedCategory.MapHomologyIso`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let F be an additive functor between abelian categories preserving finite limits and finite colimits.

`StacksDraft.DerivedCategoryHomology.mapHomologicalComplexHomologyIso`: for any complex shape c and index i, `F.mapHomologicalComplex c ⋙ homologyFunctor i ≅ homologyFunctor i ⋙ F`, with components the short-complex isomorphisms `(K.sc i).mapHomologyIso F`.

`StacksDraft.DerivedCategoryHomology.mapDerivedCategoryHomologyIso`: when both categories have derived categories, `F.mapDerivedCategory ⋙ DerivedCategory.homologyFunctor D i ≅ DerivedCategory.homologyFunctor C i ⋙ F` for every i : ℤ. It is obtained by `Localization.liftNatIso` along `DerivedCategory.Q` from the complex-level isomorphism for cochain complexes, composed with `mapDerivedCategoryFactors` and `homologyFunctorFactors`; it therefore has no explicit component formula.

The module docstring also announces three naturality identities for this isomorphism, which the file does not contain.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Homology/DerivedCategory/MapHomologyIso.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 5 declarations of the source file 2 are kept. The 3 left out are not needed by the results for which the extract is made: `StacksDraft.DerivedCategoryHomology.homologyFunctor_map_comp_eq_of_square`, `StacksDraft.DerivedCategoryHomology.homologyFunctor_map_mapDerivedCategory_map`, `StacksDraft.DerivedCategoryHomology.map_homologyFunctor_map`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
