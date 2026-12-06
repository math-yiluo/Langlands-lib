# Bounded-below objects in the affine derived equivalence

Module `StacksFrontier.AlgebraicGeometry.DerivedQCoh.AffineDerivedEquivalenceBoundedBelow`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a commutative ring `R`, with derived categories in the standard model, `isZero_homology_mapDerivedCategory_obj_iff` shows in each integer degree that cohomology of a derived `R`-module vanishes exactly when cohomology of its image under derived sheafification on `Spec R` vanishes. Sheafification is exact, so it commutes with cohomology, and it is faithful and additive, so the associated sheaf of a module is zero only when the module is zero.

`isBoundedBelow_mapDerivedCategory_obj_iff` applies this degreewise criterion to boundedness below. Consequently `exists_isBoundedBelow_iso_mapDerivedCategory` represents a bounded-below object of the derived category on `Spec R` with quasi-coherent cohomology by the derived sheafification of a bounded-below object of the derived category of `R`-modules. The unbounded affine derived equivalence supplies the representative, and the cohomology comparison supplies the bound. The essential-image characterization listed in the module docstring is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/DerivedQCoh/AffineDerivedEquivalenceBoundedBelow.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 4 declarations of the source file 3 are kept. The 1 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.StandardModel.derivedCategoryBPlus_iff_exists_isBoundedBelow_iso`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
