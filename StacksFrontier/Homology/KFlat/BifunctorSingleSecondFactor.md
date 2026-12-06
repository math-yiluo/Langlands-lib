# Totalizing against a second argument in degree zero

Module `StacksFrontier.Homology.KFlat.BifunctorSingleSecondFactor`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `F : A ⥤ B ⥤ D` be a bifunctor between abelian categories, additive in each variable, whose total complexes exist. If the second argument M is concentrated in degree zero, the total complex of `F` applied to a cochain complex K and M[0] is just its degreewise evaluation on K with M fixed. The isomorphism `totalSingleIso` identifies the one potentially nonzero row with that complex. Since `F`, being additive, sends a zero object of `A` to a functor with zero values (`isZero_obj_obj_of_isZero`), the total has vanishing cohomology in any degree where K has a zero term (`isZero_homology_mapBifunctor_single`).

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Homology/KFlat/BifunctorSingleSecondFactor.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 6 declarations of the source file 3 are kept. The 3 left out are not needed by the results for which the extract is made: `CochainComplex.KFlatBifunctor.totalSingleIso_inv_f`, `CochainComplex.KFlatBifunctor.ι_totalSingleIso_hom_f`, `CochainComplex.KFlatBifunctor.ι_totalSingleIso_hom_f_assoc`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
