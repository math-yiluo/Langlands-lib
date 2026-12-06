# A finite free stalk in the commutative stalk-ring convention

Module `StacksFrontier.AlgebraicGeometry.Modules.FiniteLocallyFreeDescent.FlatFinitePresentation`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a module `F` on a scheme `X` and a point `x`, `nonempty_stalk_linearEquiv_finsupp`: if the stalk `F_x` is free and finite over the `CommRingCat`-valued stalk `X.presheaf.stalk x`, then for some `r : ℕ` it is linearly equivalent to `ULift (Fin r) →₀ B` over the `RingCat`-valued stalk `B` of `X.ringCatSheaf`. The proof chooses a finite basis, reindexes it by `ULift (Fin r)`, and transports its coefficients along the ring isomorphism `SemilinearStalk.commStalkRingEquiv`, which matches the two scalar actions (`SemilinearStalk.comm_smul_eq`).

The module docstring announces that a sheaf of modules on a scheme is finite locally free exactly when it is flat and of finite presentation (Tag 05P2); the file holds none of these results.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Modules/FiniteLocallyFreeDescent/FlatFinitePresentation.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 11 declarations of the source file 1 are kept. The 10 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.SheafOfModules.free_stalk_of_isFlat`, `AlgebraicGeometry.SheafOfModules.free_stalk_of_isLocallyFreeData`, `AlgebraicGeometry.SheafOfModules.isFiniteLocallyFree_iff_isFlat_and_isFinitePresentation`, `AlgebraicGeometry.SheafOfModules.isFiniteLocallyFree_of_forall_exists_iso_free_over`, `AlgebraicGeometry.SheafOfModules.isFiniteLocallyFree_of_isFlat`, `AlgebraicGeometry.SheafOfModules.isFinitePresentation_of_isFiniteLocallyFree`, `AlgebraicGeometry.SheafOfModules.isFiniteType_free_generatingSections_ofEpi`, `AlgebraicGeometry.SheafOfModules.isFlat_of_isFiniteLocallyFree`, `AlgebraicGeometry.SheafOfModules.isIso_free_generatingSections_ofEpi_π`, `AlgebraicGeometry.SheafOfModules.trivializationOfIsLocallyFreeData`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- The 2 references to EGA and SGA that the source writes as attributes of that library belong to declarations left out.
