# A K-injective test for the derived power-torsion counit

Module `StacksFrontier.AlgebraicGeometry.Duality.TorsionCounit.KInjectiveCriterion`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let I be a finitely generated ideal of a commutative ring A, with derived categories at `HasDerivedCategory.standard`. `powerTorsionSubcomplexι` is the termwise inclusion of the I-power-torsion subcomplex, and `powerTorsionHomotopyInclusion_app_quotient_obj` identifies it with the canonical inclusion on the homotopy category. `isRightDerivedFunctor_derivedPowerTorsion` exhibits derived I-power torsion as a right derived functor of the torsion functor, and `isIso_derivedPowerTorsionUnit_app_of_isKInjective` makes its comparison map invertible on K-injective complexes. The theorem `isIso_derivedPowerTorsionCounit_app_Q_iff_quasiIso` says that the counit at the object represented by a K-injective complex is invertible precisely when its torsion subcomplex inclusion is a quasi-isomorphism. Invertibility of the counit depends only on the isomorphism class of the object (`isIso_derivedPowerTorsionCounit_app_of_iso`); at an object with I-power-torsion cohomology it is equivalent to invertibility of the comparison of torsion functors (`isIso_derivedPowerTorsionCounit_app_iff_isIso_compareTorsionFunctors`). These criteria do not assert that the inclusion is always a quasi-isomorphism.

The module docstring also announces invertibility of the counit at a K-injective complex whose terms are all I-power torsion; it is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Duality/TorsionCounit/KInjectiveCriterion.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 12 declarations of the source file 9 are kept. The 3 left out are not needed by the results for which the extract is made: `Dualizing.TorsionCounit.isIso_derivedPowerTorsionCounit_app_Q_of_forall_isIPowerTorsion`, `Dualizing.TorsionCounit.isIso_derivedPowerTorsionCounit_app_of_isIPowerTorsion_kInjective`, `Dualizing.TorsionCounit.isIso_powerTorsionCounit_app_of_isIPowerTorsion`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
