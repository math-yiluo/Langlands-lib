# The canonical comparison for composing bounded below right derived functors

Module `StacksFrontier.Algebra.Homology.DerivedCategory.CompositionComparisonIso`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let F : C ⥤ D and G : D ⥤ E be additive functors between abelian categories with chosen derived categories, with enough injectives in C and D. On bounded below derived categories, `CategoryTheory.Functor.rightDerivedFunctorPlusComp` is the canonical transformation R(G∘F) ⟶ RG∘RF. Its composition with the unit for R(G∘F) is the composite of the two individual units, up to the degreewise-composition comparison (`rightDerivedFunctorPlusComp_fac`, and pointwise `rightDerivedFunctorPlusComp_fac_app`). The left Kan extension property constructs the transformation from this factorization.

If F preserves injectives, the composite unit is an isomorphism on bounded below complexes of injectives, since F sends them to complexes of injectives. This gives the right derived universal property for RG∘RF (the instance `stacks_isRightDerivedFunctor_rightDerivedFunctorPlus_comp`), and `isIso_rightDerivedFunctorPlusComp` gives invertibility by uniqueness. No injective-preservation hypothesis is needed to define the map, and no left exactness is assumed anywhere. The module docstring also describes the comparison bundled as a natural isomorphism, its naturality square and a consequence on right acyclic objects; they are not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Homology/DerivedCategory/CompositionComparisonIso.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 11 declarations of the source file 6 are kept. The 5 left out are not needed by the results for which the extract is made: `CategoryTheory.Functor.rightAcyclic_obj_of_preservesInjectiveObjects`, `CategoryTheory.Functor.rightDerivedFunctorPlusCompIso`, `CategoryTheory.Functor.rightDerivedFunctorPlusCompIso_hom`, `CategoryTheory.Functor.rightDerivedFunctorPlusCompObjIso`, `CategoryTheory.Functor.rightDerivedFunctorPlusComp_naturality`.
- Renamed, the source's name being declared elsewhere as well (`licenses/Stacks/STX-RENAMES.tsv.md`): `CategoryTheory.Functor.isRightDerivedFunctor_rightDerivedFunctorPlus_comp` is `CategoryTheory.Functor.stacks_isRightDerivedFunctor_rightDerivedFunctorPlus_comp` here.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
