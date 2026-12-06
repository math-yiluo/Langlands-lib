# Gluing and finite-type approximation of quasi-coherent ideals

Module `StacksFrontier.AlgebraicGeometry.Properties.ExtendIdealSheaf`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

On a quasi-separated scheme, `extendAffineIdeal` extends an ideal on an affine open by taking the kernel of the morphism from the spectrum of the quotient ring into the ambient scheme. It recovers the given ideal on the affine open and its images on smaller affine opens. For a finite family of affine ideals compatible under restriction, `glueAffineIdeals` takes the infimum of these extensions and recovers the given local ideals.

For a quasi-compact quasi-separated scheme, `exists_fg_le_of_mem` proves that a section of a quasi-coherent ideal sheaf `K` over an affine open lies in a quasi-coherent ideal sheaf `J ≤ K` whose ideal on every affine open is finitely generated (Tag 01PF, for sheaves of ideals only). Induction over a finite affine cover uses quasi-compact overlaps to preserve finitely generated restrictions on finitely many standard opens. Generation can be checked after those localizations. Consequently `le_iSup_fg` puts `K` below the supremum of such `J` (Tag 01PG, for sheaves of ideals); only this inclusion is stated.

The module docstring also announces that the glued sheaf lies below an ambient ideal sheaf containing the local data and is finitely generated when the local data is; these results are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Properties/ExtendIdealSheaf.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 32 declarations of the source file 30 are kept. The 2 left out are not needed by the results for which the extract is made: `Stacks.IdealSheaf.fg_ideal_glueAffineIdeals`, `Stacks.IdealSheaf.glueAffineIdeals_le`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
