# Finite type of sheafified and ungraded module realizations

Module `StacksFrontier.Algebra.Category.ModuleCat.Sheaf.UngradedRealizationFiniteType`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let α : R₀ ⟶ R be a locally bijective coefficient map to a ring sheaf on (C,J), with weak additive-group sheafification and locally bijective weak equivalences. `Stacks.SheafOfModules.generates_sheafification` sends a finite family generating a module presheaf locally over an object to a generating family of its sheafification. Lift a section on a covering sieve, express it locally in the generators, then apply the semilinear sheafification unit to the coefficients and sections. Applying this on a generating cover proves `isFiniteType_presheaf_sheafification`.

For an integer-graded module M over a commutative graded algebra sheaf, `SheafOfModules.GradedModule.generatesHomogeneous_of_generates` transfers local homogeneous generation into the direct sum, including the degree n−d coefficient for a generator of degree d acting in degree n. It yields `isFiniteType_presheaf_totalPresheafMod` from graded finite type. With ring and additive sheafification and locally bijective weak equivalences for both, `isFiniteType_presheaf_ungradedSheaf` gives sectionwise finite type of the total module `M.ungradedSheaf`, a sheaf of modules over the ungraded realization of the algebra. `isFiniteType_ungradedSheaf` upgrades this to finite type in the module-sheaf category under the additional additive sheafification and local-bijectivity hypotheses on each slice.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Category/ModuleCat/Sheaf/UngradedRealizationFiniteType.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
