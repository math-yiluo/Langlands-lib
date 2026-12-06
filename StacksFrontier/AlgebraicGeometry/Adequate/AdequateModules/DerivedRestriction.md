# Exact functors and cohomology on derived categories

Module `StacksFrontier.AlgebraicGeometry.Adequate.AdequateModules.DerivedRestriction`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For an additive functor G : A ⥤ A′ between abelian categories with derived categories, assume G preserves finite limits and finite colimits. `DerivedCategoryB.mapDerivedCategoryHomologyIso` gives, for every n : ℤ, a natural isomorphism `G.mapDerivedCategory ⋙ DerivedCategory.homologyFunctor A' n ≅ DerivedCategory.homologyFunctor A n ⋙ G`. On complexes it is `ShortComplex.mapHomologyIso` for the short complex in degree n, natural in maps of complexes. Both sides factor through the localization functor `DerivedCategory.Q` (by `Functor.mapDerivedCategoryFactors` and `DerivedCategory.homologyFunctorFactors`), and `Localization.liftNatIso` descends the isomorphism to the derived category.

The module docstring announces the functors induced on the subcategories `D_B` cut out by cohomology in a given class, the restriction of a derived adjunction to them, and the adjoint functors between D_QCoh(S) and D_Adeq(𝒪) of Tag 070W; none of these is in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Adequate/AdequateModules/DerivedRestriction.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 17 declarations of the source file 1 are kept. The 16 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- 4 commands that are not declarations are left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
