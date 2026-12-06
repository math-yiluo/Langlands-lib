# Cohomology and the derived action of an exact functor

Module `StacksFrontier.Algebra.Homology.DerivedCategory.MapDerivedCategoryHomology`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For an additive functor F between abelian categories preserving finite limits and colimits, `mapHomologicalComplexShortComplexIso` identifies the short complex at a degree after applying F with F of the short complex at that degree; the two agree definitionally. For chosen derived categories, `mapDerivedCategoryHomologyIso` gives Hⁿ(FK) ≅ F(Hⁿ(K)), naturally in K. The cochain-level comparison `mapDerivedCategoryHomologyIsoAux` uses the commutation of F with homology of complexes and the factorization of cohomology through localization; the natural isomorphism then descends along localization at quasi-isomorphisms. The invertibility criterion announced in the module docstring is not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Homology/DerivedCategory/MapDerivedCategoryHomology.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 5 declarations of the source file 3 are kept. The 2 left out are not needed by the results for which the extract is made: `CategoryTheory.Functor.isIso_homologyFunctor_map_mapDerivedCategory_map_iff`, `CategoryTheory.Functor.isIso_mapDerivedCategory_map_iff`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
