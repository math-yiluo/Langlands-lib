# Derived restriction to the affine Zariski site

Module `StacksFrontier.AlgebraicGeometry.DerivedQCoh.AffineOpensDerivedComparison`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Restriction to affine opens gives an additive equivalence of module sheaves and preserves finite limits and finite colimits. `Scheme.affineOpensDerivedRestrictionEquivalence` derives this equivalence, with functor the map induced by restriction (`Scheme.affineOpensDerivedRestrictionEquivalence_functor`); the derived categories are taken at free `HasDerivedCategory` instances of one morphism universe.

The result `Scheme.derivedCategoryB_isQuasicoherentOnSite_affineOpensRestriction_iff` compares quasi-coherence of all cohomology objects before and after restriction. Exactness identifies the cohomology of the restriction with the restriction of cohomology, and the module equivalence preserves and reflects the site quasi-coherence predicate. Restricting the derived equivalence to the resulting full subcategories, the target being `Scheme.affineOpensQuasicoherentDerivedCategory`, gives `Scheme.quasicoherentDerivedAffineOpensEquivalence`. The equality of site and scheme quasi-coherence for modules on the scheme (`Scheme.isQuasicoherent_eq_isQuasicoherentOnSite_ringCatSheaf`) allows the same equivalence to be expressed using the scheme predicate in `Scheme.quasicoherentDerivedAffineOpensEquivalenceOfIsQuasicoherent`.

This is the affine Zariski site step of Tag 0GZZ, for an arbitrary scheme; it does not change the site to the chaotic topology. The module docstring says the ambient equivalence comes with shift and triangulated-functor instances; those instances are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/DerivedQCoh/AffineOpensDerivedComparison.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 14 declarations of the source file 12 are kept. The 2 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.Scheme.commShift_affineOpensDerivedRestrictionEquivalence_functor`, `AlgebraicGeometry.Scheme.isTriangulated_affineOpensDerivedRestrictionEquivalence_functor`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
