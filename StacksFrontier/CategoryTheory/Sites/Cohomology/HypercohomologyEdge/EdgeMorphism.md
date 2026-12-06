# Comparing derived sections and cohomology sheafification

Module `StacksFrontier.CategoryTheory.Sites.Cohomology.HypercohomologyEdge.EdgeMorphism`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `(C, O)` be a ringed site with sheafification and `WEqualsLocallyBijective` for abelian groups; site, ring and module universes are independent. With `SheafOfModules O` Grothendieck abelian, `derivedSections O U` is the unbounded right derived functor of `homotopySections O U` (sections over `U`, with values in modules over `O(U)`), and `derivedSectionsPresheaf O` that of `homotopySectionsPresheaf O` (the forgetful functor to presheaves of modules, i.e. sections over all objects at once).

- `sectionsEvaluationIso`: evaluating the degree-`q` cohomology presheaf of `derivedSectionsPresheaf O K` at `U` gives the degree-`q` cohomology of `derivedSections O U K`, naturally in `K`.
- `sheafificationCohomologyPresheafIso`: sheafifying that cohomology presheaf gives the degree-`q` cohomology sheaf of `K`, naturally in `K`.

Each is `Functor.rightDerivedNatIso` applied to an underived comparison on homotopy categories (`homotopySectionsEvaluationIso`, `homotopySheafificationHomologyIso`), using that a total right derived functor composed with any functor is again right derived (Tag 0BKV) and, for the second, that homology on the derived category is right derived from homology on the homotopy category (`isRightDerivedFunctor_homologyFunctor`). The underived comparisons use that evaluation and sheafification commute with homology and, for sheafification, that the counit of the sheafification adjunction is invertible. `sheafification_additive` and `sheafification_preservesFiniteColimits` record that sheafification is additive and preserves finite colimits, and `evaluation_additive` that evaluation is additive.

The module docstring also announces the edge morphism `H^q(U, K) ⟶ Γ(U, H^q(K))` itself and its description as the unit of sheafification; these are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Cohomology/HypercohomologyEdge/EdgeMorphism.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 18 declarations of the source file 13 are kept. The 5 left out are not needed by the results for which the extract is made: `Stacks.Cohomology.HypercohomologyEdge.cohomologyPresheafUnit`, `Stacks.Cohomology.HypercohomologyEdge.cohomologyPresheafUnit_app`, `Stacks.Cohomology.HypercohomologyEdge.hypercohomologyEdge`, `Stacks.Cohomology.HypercohomologyEdge.hypercohomologyEdge_app`, `Stacks.Cohomology.HypercohomologyEdge.isIso_hypercohomologyEdge_app_iff`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
