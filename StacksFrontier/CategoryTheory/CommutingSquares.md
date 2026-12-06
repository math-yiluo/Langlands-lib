# Pasting two commuting squares

Module `StacksFrontier.CategoryTheory.CommutingSquares`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Two commuting squares with a common edge paste to a commuting outer square: from f ≫ u' = u ≫ g and g ≫ v' = v ≫ k follows f ≫ u' ≫ v' = u ≫ v ≫ k. `square_comp'` states this with the composite u ≫ v ≫ k bracketed to the right, `square_comp` with (u ≫ v) ≫ k bracketed to the left. Both follow by substituting the two square equations and reassociating.

The module docstring also announces versions for three squares, factorization arguments and naturality squares; these are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/CommutingSquares.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 15 declarations of the source file 2 are kept. The 13 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
