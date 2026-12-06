# Bounded-below derived functors from right-acyclic resolutions

Module `StacksFrontier.Algebra.Homology.DerivedCategory.RightDerivedFunctorInjective.AcyclicResolutions`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For an additive F : C ⥤ D between abelian categories with chosen derived categories, put G = Q⁺ ∘ K⁺(F) : K⁺(C) ⥤ D⁺(D). Assume every X of C embeds by a monomorphism into an object Y whose single complex Y[0] computes the right derived functor of G (`ComputesRightDerived`, Stacks 05SX). Then `hasRightDerivedFunctor_of_enough_source_acyclic_objects` gives a pointwise right derived functor for G; the resulting functor on D⁺(C) is triangulated and its unit is invertible at bounded-below complexes whose terms satisfy `F.stacksRightAcyclic` (the unit is invertible at X[0]). The theorem `hasDerivedFunctors_of_enough_acyclic_objects` (Stacks 05TA) adds the dual assertion for Fᵒᵖ on K⁺(Cᵒᵖ) under the analogous hypothesis on epimorphisms, using chosen derived categories of the opposites.

For any right derived functor (RF, α) on D⁺, `isIso_unit_and_isGE_of_enough_source_acyclic_objects` gives invertibility of α at bounded-below complexes whose terms Y have Y[0] computing the derived functor, and preservation of lower cohomological bounds; `computesRightDerived_iff_isIso_unit_of_enough_source_acyclic_objects` shows that a complex computes the derived functor exactly when α is invertible there.

The proof builds bounded-below resolutions with terms in the class of objects whose single complexes compute the derived functor. On bounded complexes with such terms the unit is invertible by induction along stupid truncation triangles; the bounded-below case checks one cohomology degree at a time. A quasi-isomorphism has acyclic mapping cone and conversely (`acyclic_mappingCone`, `quasiIso_of_acyclic_mappingCone`), and the image under F of the cone of a quasi-isomorphism between such complexes is acyclic, so F preserves these quasi-isomorphisms. Enough resolutions in a full subcategory give a right derivability structure for a class with a left calculus of fractions (`rightDerivability_of_resolutions`); the quasi-isomorphisms of K⁺ are saturated (`quasiIsoPlus_isSaturated`), and mapping-cone triangles give exactness. `computesRightDerived_iff_isIso_app` is the general fact that, when every object maps by a morphism of the class to one where α is invertible, computing the derived functor at X is invertibility of α at X. The embedding hypothesis refers to computation of a pointwise value, not merely unit invertibility for an arbitrary non-pointwise presentation.

The module docstring also announces Leray's acyclicity lemma (Stacks 015E); it is not in this file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [05TA](https://stacks.math.columbia.edu/tag/05TA) | `hasDerivedFunctors_of_enough_acyclic_objects` |  |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 4 XVII 1.2.7 | `hasRightDerivedFunctor_of_enough_source_acyclic_objects` |  |
| SGA | 4 XVII 1.2.7 | `hasDerivedFunctors_of_enough_acyclic_objects` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Homology/DerivedCategory/RightDerivedFunctorInjective/AcyclicResolutions.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 45 declarations of the source file 41 are kept. The 4 left out are not needed by the results for which the extract is made: `CategoryTheory.Functor.isGE_of_isRightDerivedValueAt_plus`, `CategoryTheory.Functor.isIso_homologyFunctor_map_of_comp_eq`, `CategoryTheory.Functor.isIso_ι_app_of_computesRightDerived_single_of_isRightDerivedValueAt`, `CategoryTheory.Functor.isSaturated_and_isCompatibleWithTriangulation_quasiIsoPlus`.
- 4 commands that are not declarations are left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 2 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
