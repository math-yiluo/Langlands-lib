# Exactness data for restriction of module sheaves

Module `StacksFrontier.AlgebraicGeometry.PseudoCoherent.StrictlyPerfectLocalRep`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For an open of a ringed space, the equivalence between module sheaves on the slice site over that open and module sheaves on the restricted ringed space preserves finite colimits. The instance `overToRestricted_preservesFiniteColimits` records this, since an equivalence preserves all colimits. The file also registers, as global instances, additivity of that equivalence (`overToRestricted_additive`) and preservation of finite limits and finite colimits by `restrictModules` (`restrictModules_preservesFiniteLimits`, `restrictModules_preservesFiniteColimits`), declared in other files. The module docstring announces Tag 08C9 and further results on local representatives of derived morphisms out of strictly perfect complexes; these are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/PseudoCoherent/StrictlyPerfectLocalRep.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 11 declarations of the source file 1 are kept. The 10 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.RingedSpace.exists_local_complex_map`, `AlgebraicGeometry.RingedSpace.exists_local_complex_map_of_instances`, `AlgebraicGeometry.RingedSpace.exists_local_homotopy_zero_of_derived_eq_zero`, `AlgebraicGeometry.RingedSpace.exists_local_lift_homotopy_restrictModules`, `AlgebraicGeometry.RingedSpace.exists_local_lift_of_left_fac`, `AlgebraicGeometry.RingedSpace.isIso_homologyMap_and_epi_of_quasiIso`, `AlgebraicGeometry.RingedSpace.overToRestricted_preservesFiniteLimits`, `CategoryTheory.Functor.mapDerivedCategory_map_eq_of_lift`, `CochainComplex.exists_homotopy_lift_of_comp_natIso`, `CochainComplex.nonempty_homotopy_zero_of_lift_homotopy_id`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- The one reference to EGA or SGA that the source writes as an attribute of that library belongs to a declaration left out.
