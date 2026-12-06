# Pointwise left derivation on unbounded complexes

Module `StacksFrontier.Algebra.Homology.DerivedCategory.UnboundedComplexes.LeftDerivedFunctor`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let F be a right exact additive functor between abelian categories with chosen derived categories, and P a class containing a zero object, closed under binary biproducts, and providing epimorphisms onto every object. Assume F sends acyclic strictly bounded-above complexes of P-objects to acyclic complexes, both categories have colimits of shape ℕ that are exact, and F preserves these colimits. Then `hasPointwiseLeftDerivedFunctor_of_acyclic_mapHomologicalComplex` (Stacks 0794, in Mathlib's form) gives a pointwise left derived functor of K(F) followed by localization, on the whole unbounded homotopy category, along localization at quasi-isomorphisms.

The category of P-cellular complexes supplies resolutions by ladders of bounded-above P-complexes. For a quasi-isomorphism between such complexes, `quasiIso_mapHomologicalComplex_of_isPCellular` uses common resolutions of the finite stages to compare cohomology after applying F; exact sequential colimits turn these stage comparisons into an isomorphism on the cohomology of the full complexes. Hence the cellular subcategory derives the functor (`derives_cellularLocalizerMorphism`), and the resulting derivability structure gives the pointwise Kan extension. The file also restates the instance that the map from an upper truncation is a monomorphism (`CochainComplex.mono_ιTruncLE`). The module docstring also mentions Stacks' own form of the conclusion (essential constancy of a pro-object at every object) and absoluteness; neither is in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Homology/DerivedCategory/UnboundedComplexes/LeftDerivedFunctor.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 12 declarations of the source file 7 are kept. The 5 left out are not needed by the results for which the extract is made: `CategoryTheory.Functor.isLeftDerivable_of_acyclic_mapHomologicalComplex`, `CategoryTheory.Functor.isLeftDerivedFunctor_comp_of_acyclic_mapHomologicalComplex`, `CochainComplex.derivedIsoOfQuasiIso`, `HomotopyCategory.isSaturatedMultiplicative_quasiIso`, `StacksDraft.UnboundedLeftDerivedFunctor.solution_postcomp`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
