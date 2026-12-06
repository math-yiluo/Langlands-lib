# Locally bijective maps identify module sheafifications

Module `StacksFrontier.AlgebraicGeometry.SheafSymmetricAlgebra.SheafifyRestrict`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `α : R₀ ⟶ R` be a locally injective and locally surjective map from a presheaf of rings to a sheaf of rings on a site where weak sheafification of abelian groups exists and its weak equivalences are the locally bijective maps. A map of presheaves of `R₀`-modules which is locally injective and locally surjective becomes an isomorphism after sheafification along `α` (`isIso_sheafification_map_of_isLocallyBijective`). If the map goes from a presheaf `P` to a sheaf of `R`-modules `N` with scalars restricted along `α`, then the sheafification of `P` is isomorphic to `N`, by that map followed by the invertible counit (`sheafificationIsoOfIsLocallyBijective`).

For a scheme, the unit from a presheaf of modules to its sheafification is itself locally injective and locally surjective, by the corresponding underlying-presheaf facts (the instances `isLocallyInjective_sheafifyUnit`, `isLocallySurjective_sheafifyUnit`).

The module docstring announces the comparison of restriction to an open with sheafification and its application to the symmetric algebra, which are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/SheafSymmetricAlgebra/SheafifyRestrict.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 14 declarations of the source file 4 are kept. The 10 left out are not needed by the results for which the extract is made: `Stacks.AlgebraicGeometry.SheafifyRestrict.isLocallyInjective_presheafRestrict_map`, `Stacks.AlgebraicGeometry.SheafifyRestrict.isLocallySurjective_presheafRestrict_map`, `Stacks.AlgebraicGeometry.SheafifyRestrict.isQuasicoherentPieces_of_restrict_sheafification`, `Stacks.AlgebraicGeometry.SheafifyRestrict.opensComparison`, `Stacks.AlgebraicGeometry.SheafifyRestrict.presheafRestrict`, `Stacks.AlgebraicGeometry.SheafifyRestrict.presheafRestrict_obj_eq`, `Stacks.AlgebraicGeometry.SheafifyRestrict.restrictFunctor_obj_val`, `Stacks.AlgebraicGeometry.SheafifyRestrict.restrictPieceIso`, `Stacks.AlgebraicGeometry.SheafifyRestrict.restrictSheafificationIso`, `Stacks.AlgebraicGeometry.SheafifyRestrict.ringComparison`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
