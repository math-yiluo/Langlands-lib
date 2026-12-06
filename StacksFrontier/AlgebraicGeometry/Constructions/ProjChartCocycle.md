# Ratios of sections on a nonvanishing open

Module `StacksFrontier.AlgebraicGeometry.Constructions.ProjChartCocycle`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let L be invertible on Y, `n ≥ 0`, and `t, x` global sections of `L^(⊗n)`. On V contained in the nonvanishing open of t, `ratioOf` defines `x/t` by applying the inverse of the trivialization by t to `x|_V`. `resTop_eq_ratioOf_smul` gives `x|_V = (x/t)t|_V`, and `ratioOf_eq_of_resTop_eq` gives uniqueness by applying the inverse trivialization. `ratioOfHom` is the additive map in x, a composite of restriction and the inverse trivialization. `ratioOf_self` gives the constant section 1 on V.

The module docstring's subject, the agreement of the charts into `Proj` on overlaps and the morphism glued from them, is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Constructions/ProjChartCocycle.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 33 declarations of the source file 6 are kept. The 27 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- 9 commands that are not declarations are left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
