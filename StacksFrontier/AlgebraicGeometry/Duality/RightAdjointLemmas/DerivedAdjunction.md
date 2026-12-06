# Derived adjunction with an exact left adjoint

Module `StacksFrontier.AlgebraicGeometry.Duality.RightAdjointLemmas.DerivedAdjunction`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

In a Grothendieck abelian category, `exists_quasiIso_isKInjective` supplies a quasi-isomorphism from every cochain complex to a K-injective one, its functorial K-injective resolution. When every complex has such a replacement, `hasPointwiseRightDerivedFunctor_of_exists_isKInjective` gives every functor out of the homotopy category a pointwise right derived functor along quasi-isomorphisms. The auxiliary `terminalCostructuredArrowOfBijective` finds a terminal object in a costructured-arrow category from a representative of the target with bijective induced Hom maps. `isColimitOfIsoTerminal` and `preservesColimitOfTerminal` compute and preserve a colimit by evaluating at a terminal index.

`isRightDerivedFunctor_comp_mapDerivedCategory` shows that a right derived functor RF of an additive F, followed by the functor induced by an exact G, is again a right derived functor: a K-injective replacement gives a terminal index for the pointwise Kan extension, so every functor preserves it. `isLeftDerivedFunctor_mapDerivedCategory` and `isLeftDerivedFunctor_mapDerivedCategory_comp` hold because the exact G already inverts quasi-isomorphisms.

For G ⊣ F between abelian categories, with G additive and exact and F additive, and any models `HasDerivedCategory.{w}`, `derivedAdjunction` constructs the adjunction between the functor induced by G on derived categories and the supplied total right derived functor RF, given K-injective replacements on the source of F. These left and right derived functor properties let the homotopy-category adjunction descend.

The module docstring also announces descriptions of the unit and counit of this adjunction; they are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Duality/RightAdjointLemmas/DerivedAdjunction.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 13 declarations of the source file 11 are kept. The 2 left out are not needed by the results for which the extract is made: `Stacks.DerivedFunctor.derivedAdjunction_counit_app`, `Stacks.DerivedFunctor.derivedAdjunction_unit_app`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
