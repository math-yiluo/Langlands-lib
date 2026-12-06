# The stalk ideal from sections on an affine neighbourhood

Module `StacksFrontier.AlgebraicGeometry.Divisors.FittingIdeals.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For ideal-sheaf data I on X, `IdealSheafData.stalk` at s is the supremum, over affine opens U containing s, of the extensions of I(U) to 𝒪_{X,s} along the germ maps. The theorem `IdealSheafData.stalk_eq_map_germ` shows that any one of these affine neighbourhoods computes the supremum. To compare two choices, take a smaller affine neighbourhood in their intersection and use the compatibility of the ideal with restriction and of the germ maps with composition.

The Fitting-ideal criterion for generation near a point mentioned in the module docstring is not a result of this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Divisors/FittingIdeals/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 25 declarations of the source file 2 are kept. The 23 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- 1 command that is not a declaration is left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
