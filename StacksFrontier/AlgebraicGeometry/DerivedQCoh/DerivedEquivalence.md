# Derived categories under an equivalence of abelian categories

Module `StacksFrontier.AlgebraicGeometry.DerivedQCoh.DerivedEquivalence`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

An equivalence E between abelian categories with chosen derived categories, whose functor is assumed additive, induces an equivalence `Equivalence.mapDerivedCategory` of derived categories, built with `Localization.equivalence`. The forward and inverse functors are the degreewise induced functors of E and its inverse. The unit and counit of E give isomorphisms of the two composites with the identity on complexes, and the factorization through localization at quasi-isomorphisms carries those isomorphisms to the derived categories, as `mapDerivedCategoryCompInverseIso` and `mapDerivedCategoryCompFunctorIso`. `Equivalence.mapDerivedCategory_functor` and `Equivalence.mapDerivedCategory_inverse` identify the functors of the equivalence, and the instance `isEquivalence_mapDerivedCategory` records that the induced functor of E is an equivalence.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/DerivedQCoh/DerivedEquivalence.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
