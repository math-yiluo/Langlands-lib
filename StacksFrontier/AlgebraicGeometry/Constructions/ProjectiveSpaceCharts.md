# Standard opens of projective space over a base scheme

Module `StacksFrontier.AlgebraicGeometry.Constructions.ProjectiveSpaceCharts`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a scheme `S` in universe `u`, `standardOpen n S i` is the `i`-th standard open of `ℙⁿ_S`, for `i : Fin (n + 1)`: the preimage of `D₊(Tᵢ)` under the projection to the integral model over `ULift.{u} ℤ`. `iSup_standardOpen_eq_top` pulls back the cover of the integral model by the `D₊(Tᵢ)` and shows that these opens cover `ℙⁿ_S`.

If `S` is affine, the instance `isAffineHom_toIntegralAtUniverse` makes the projection affine, as the base change of the affine morphism from `S` to the terminal scheme. `isAffineOpen_standardOpen` then deduces that each standard open is affine, as the preimage of the affine open `D₊(Tᵢ)`. No chart isomorphism with affine space is asserted in this file, although the module docstring announces two.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Constructions/ProjectiveSpaceCharts.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 7 declarations of the source file 4 are kept. The 3 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.ProjectiveSpace.affineSpaceChartReindex`, `AlgebraicGeometry.ProjectiveSpace.basicOpenXIsoAffineSpace`, `AlgebraicGeometry.ProjectiveSpace.basicOpenXIsoSpec`.
- Renamed, the source's name being declared elsewhere as well (`licenses/Stacks/STX-RENAMES.tsv.md`): `AlgebraicGeometry.ProjectiveSpace.iSup_standardOpen_eq_top` is `AlgebraicGeometry.StacksProjectiveSpace.iSup_standardOpen_eq_top` here; `AlgebraicGeometry.ProjectiveSpace.isAffineHom_toIntegralAtUniverse` is `AlgebraicGeometry.StacksProjectiveSpace.isAffineHom_toIntegralAtUniverse` here; `AlgebraicGeometry.ProjectiveSpace.isAffineOpen_standardOpen` is `AlgebraicGeometry.StacksProjectiveSpace.isAffineOpen_standardOpen` here; `AlgebraicGeometry.ProjectiveSpace.standardOpen` is `AlgebraicGeometry.StacksProjectiveSpace.standardOpen` here.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
