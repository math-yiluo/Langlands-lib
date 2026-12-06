# Integral and birational admissible blowups

Module `StacksFrontier.AlgebraicGeometry.Chow.ChernClassDerived.Independence`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let X be integral and b : X′ → X a U-admissible blowup for a nonempty open U. `IsAdmissibleBlowup.exists_ne_bot` exhibits b as the blowup in a nonzero ideal sheaf: the support of the centre is disjoint from U, while the zero ideal has support all of X. The blowup in a nonzero ideal of an integral scheme is integral and birational, so the presenting isomorphism gives `IsAdmissibleBlowup.isIntegral` and `IsAdmissibleBlowup.isBirational`. The module docstring announces Tag 0ESZ, that the total Chern class of a complex depends only on its derived object, with the steps of its proof; none of them is in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Chow/ChernClassDerived/Independence.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 12 declarations of the source file 3 are kept. The 9 left out are not needed by the results for which the extract is made: `Stacks.Chow.complexChern_eq_of_iso`, `Stacks.Chow.exists_isBirational_op_complexChern_eq_of_iso`, `Stacks.Chow.exists_window_of_finsupp`, `Stacks.Chow.isFiniteLocallyFreeOfRank_complexRank`, `Stacks.Chow.op_complexChern_eq_of_iso_of_isIntegral`, `Stacks.Chow.op_id_complexChernBounded`, `Stacks.Chow.op_id_complexChernBounded_eq_of_iso`, `Stacks.Chow.pullbackComplexQIso`, `Stacks.Chow.units_map_opRingHom_complexChernFactor`.
- 2 commands that are not declarations are left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
