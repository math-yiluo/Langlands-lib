# The dimension of the local ring at a coheight-one point

Module `StacksFrontier.AlgebraicGeometry.Chow.KeyFormula.Local.StalkDimension`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a point x of a scheme X with coheight one, `ringKrullDim_stalk_eq_one_of_coheight_eq_one` identifies the Krull dimension of the stalk with one, by the equality of stalk dimension and point coheight. `krullDimLE_one_stalk_of_coheight_eq_one` gives the corresponding bound in the form `Ring.KrullDimLE 1`. No integrality or Noetherianity is needed for these statements.

The module docstring also announces the codimension-two case, the tame symbol at a codimension-one point and the reciprocity law of Tag 0EAX; none of these is in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Chow/KeyFormula/Local/StalkDimension.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 8 declarations of the source file 2 are kept. The 6 left out are not needed by the results for which the extract is made: `Stacks.Chow.finsum_fracTameSymbolOrderAt_stalk_eq_zero`, `Stacks.Chow.ringKrullDim_stalk_eq_two_of_coheight_eq_two`, `Stacks.Chow.ringKrullDim_stalk_genericPoint_eq_one`, `Stacks.Chow.tameSymbolAtCoheightOne`, `Stacks.Chow.tameSymbolAtCoheightOne_regularFractionUnit`, `Stacks.Chow.tameSymbolAtGenericPoint`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- The one reference to EGA or SGA that the source writes as an attribute of that library belongs to a declaration left out.
