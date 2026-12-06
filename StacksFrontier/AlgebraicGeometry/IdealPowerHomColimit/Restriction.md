# The unit ideal away from the closed support

Module `StacksFrontier.AlgebraicGeometry.IdealPowerHomColimit.Restriction`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let I : `X.IdealSheafData` be a quasi-coherent sheaf of ideals on a scheme X and U an affine open of X disjoint from the closed set `I.support` that I cuts out. `AlgebraicGeometry.Scheme.IdealSheafData.stacks_ideal_eq_top_of_disjoint_support` proves `I.ideal U = ⊤`: the ideal of sections of I over U is the unit ideal of Γ(X, U). The zero locus of `I.ideal U` in Spec Γ(X, U) maps under the chart `U.2.fromSpec` onto U ∩ `I.support`, which is empty, and an ideal with empty zero locus is the unit ideal.

The results on the ideal-power filtration away from V(I) that the module docstring announces are not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/IdealPowerHomColimit/Restriction.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 6 declarations of the source file 1 are kept. The 5 left out are not needed by the results for which the extract is made: `Stacks.AlgebraicGeometry.IdealPowerHomColimit.isIso_restrict_idealPowerMultipleMap`, `Stacks.AlgebraicGeometry.IdealPowerHomColimit.isIso_restrict_idealPowerMultipleMap_idealComplement`, `Stacks.AlgebraicGeometry.IdealPowerHomColimit.isIso_restrict_idealPowerMultiple_ι`, `Stacks.AlgebraicGeometry.IdealPowerHomColimit.isIso_restrict_idealPowerMultiple_ι_idealComplement`, `Stacks.AlgebraicGeometry.IdealPowerHomColimit.mem_idealPowerMultiple_of_disjoint_support`.
- Renamed, the source's name being declared elsewhere as well (`licenses/Stacks/STX-RENAMES.tsv.md`): `AlgebraicGeometry.Scheme.IdealSheafData.ideal_eq_top_of_disjoint_support` is `AlgebraicGeometry.Scheme.IdealSheafData.stacks_ideal_eq_top_of_disjoint_support` here.
- 1 command that is not a declaration is left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
