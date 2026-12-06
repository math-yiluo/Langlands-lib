# Additivity of the embedding into extended integers

Module `StacksFrontier.AlgebraicGeometry.Chow.FlatPullback.ExtendedIntegers`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For integers `a, b`, `Stacks.Chow.coe_add_coe_eq_coe_add` identifies the image of `a + b` in the extended integers with the sum of the images of `a, b`. The proof writes `EInt` as `WithBot (WithTop ℤ)` and applies additivity of the coercion for each extension in turn.

The module docstring also announces translation by an integer as an order isomorphism of `EInt` and its commutation with suprema; neither is in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Chow/FlatPullback/ExtendedIntegers.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 4 declarations of the source file 1 are kept. The 3 left out are not needed by the results for which the extract is made: `Stacks.Chow.eintAddRight`, `Stacks.Chow.eintAddRight_apply`, `Stacks.Chow.iSup_add_coe`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
