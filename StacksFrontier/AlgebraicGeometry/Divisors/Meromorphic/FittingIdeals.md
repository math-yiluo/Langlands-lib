# Finite type for quasi-coherent ideal sheaves

Module `StacksFrontier.AlgebraicGeometry.Divisors.Meromorphic.FittingIdeals`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`Scheme.IdealSheafData.IsFiniteType` says that, for ideal-sheaf data I on a scheme, the ideal I(U) is finitely generated for every affine open U. It is a condition on each affine open, not the existence of one global generating family. The Fitting ideal sheaves, their description on affine opens, their compatibility with base change and their finite type, which the module docstring announces, are not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Divisors/Meromorphic/FittingIdeals.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 13 declarations of the source file 1 are kept. The 12 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- The 3 references to EGA and SGA that the source writes as attributes of that library belong to declarations left out.
