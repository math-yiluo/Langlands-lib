# Bounded-below images with cohomology in a weak Serre class

Module `StacksFrontier.Algebra.Homology.DerivedCategory.BoundedBelowSerreImage`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Given a triangulated functor R : D(A) ⥤ D(A′) preserving each lower bound and a weak Serre class B′ of A′ (`WeakSerre.IsWeakSerre`), `DerivedCategoryB.derivedCategoryBPlus_map_obj_of_isGE` shows that the image of a bounded-below object lies in `derivedCategoryBPlus B'`, that is, is bounded below with all cohomology in B′, provided that the image of each of its cohomology objects, placed in degree zero, does.

The preimage property is invariant under isomorphisms, stable under shifts, and closed under middle terms of distinguished triangles (`derivedCategoryBPlus_inverseImage_isClosedUnderIsomorphisms`, `derivedCategoryBPlus_inverseImage_isStableUnderShift`, `derivedCategoryBPlus_inverseImage_isTriangulatedClosed₂`), because `derivedCategoryBPlus B'` has these properties for a weak Serre B′ and R commutes with shifts and preserves distinguished triangles. The bounded-window argument then passes from the heart inputs to finite truncations. In degree q the upper truncation at q+1 remains above q after applying the functor, so the finite truncation determines the desired cohomology.

The file also shows that a weak Serre class in the closure form `IsWeakSerreClass` (Tag 0754) satisfies the five-term exactness form of Tag 02MO (`WeakSerre.isWeakSerre_of_isWeakSerreClass`), that cohomological boundedness below is a lower bound for the canonical t-structure (`DerivedCategoryB.isBoundedBelow_iff_exists_isGE`), and that an object of a weak Serre class B placed in degree zero lies in `derivedCategoryBPlus B` (`derivedCategoryBPlus_singleFunctor_obj`).

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Homology/DerivedCategory/BoundedBelowSerreImage.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 11 declarations of the source file 7 are kept. The 4 left out are not needed by the results for which the extract is made: `DerivedCategoryB.derivedCategoryBBounded_eq_bounded_inf`, `DerivedCategoryB.isBoundedAbove_iff_exists_isLE`, `DerivedCategoryB.isTriangulated_derivedCategoryB`, `DerivedCategoryB.isTriangulated_derivedCategoryBBounded`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
