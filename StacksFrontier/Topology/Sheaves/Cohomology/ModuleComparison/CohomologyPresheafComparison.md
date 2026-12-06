# Module-sheaf cohomology over an object and Mathlib's cohomology presheaf

Module `StacksFrontier.Topology.Sheaves.Cohomology.ModuleComparison.CohomologyPresheafComparison`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let J be a Grothendieck topology on a small category C, R a sheaf of rings for J (all in one universe u), U an object of C and n ∈ ℕ. The file assumes that abelian sheafification exists on J and that sheaves of abelian groups have `HasExt` and injective resolutions.

`rightDerivedSectionsIsoCohomologyPresheaf` is an isomorphism, for a sheaf of R-modules F, between the n-th right derived functor of `SheafOfModules.toSheaf R ⋙` (sections over U), evaluated at F, and Mathlib's `Sheaf.H'` of the underlying abelian sheaf of F in degree n at U. It composes `ModuleSheafCohomology.sectionsComparisonIso` (forgetting the module structure before or after deriving) with the inverse of `SiteSections.cohomologyIsoRightDerivedSections` (Ext out of the free abelian sheaf on the Yoneda presheaf of U). `isZero_rightDerivedSections_iff_isZero_cohomologyPresheaf` deduces that one is zero exactly when the other is.

The second factor is a chosen isomorphism, so nothing is claimed about agreement with the canonical maps in degree 0. The module docstring cites Tag 03FD.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/Cohomology/ModuleComparison/CohomologyPresheafComparison.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
