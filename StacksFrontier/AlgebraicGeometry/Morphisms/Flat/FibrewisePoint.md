# Transitivity of relative flatness at a point

Module `StacksFrontier.AlgebraicGeometry.Morphisms.Flat.FibrewisePoint`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For morphisms of schemes `f : X ⟶ Y` and `g : Y ⟶ S`, `isFlatOverAt_comp` says that an `𝒪_X`-module `F` flat over `Y` at `x` is flat over `S` (along `f ≫ g`) at `x` if `g` is flat at `f x`. It is `AlgebraicGeometry.IsFlatOverAt.comp` applied to the underlying morphisms of ringed spaces; no finiteness hypothesis is needed.

The fibrewise criterion of Tag 039C that the module docstring announces, with its main results, is not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Morphisms/Flat/FibrewisePoint.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 7 declarations of the source file 1 are kept. The 6 left out are not needed by the results for which the extract is made: `Stacks.Flatness.flat_and_flat_fibre_stalk_iff`, `Stacks.Flatness.flat_and_flat_fibre_stalk_sheaf_iff`, `Stacks.Flatness.flat_and_flat_quotient_smul_top_iff`, `Stacks.Flatness.flat_of_linearEquiv_of_surjective`, `Stacks.Flatness.flat_quotient_smul_top_of_flat`, `Stacks.Flatness.isScalarTower_quotient_smul_top`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
