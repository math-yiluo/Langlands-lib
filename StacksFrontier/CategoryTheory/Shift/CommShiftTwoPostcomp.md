# Two-variable shift coherence under postcomposition

Module `StacksFrontier.CategoryTheory.Shift.CommShiftTwoPostcomp`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

A functor commuting with shifts by a commutative monoid carries the isomorphism `shiftComm` interchanging two shifts to the corresponding interchange after applying its shift comparisons. The file proves this for the comparison and its inverse (`Functor.map_shiftComm_hom`, `Functor.map_shiftComm_inv`). For a bifunctor `G` with coherent shifts in both variables (`CommShift₂` for a setup `h`), postcomposition with `H` inherits the shift isomorphisms and their coherence for a setup `h'` provided `H` carries the commutation factor of `h` to that of `h'` (`Functor.CommShift₂.postcomp`). The proof composes the shift comparisons and reduces the coherence to that of `G` and `map_shiftComm_inv`.

For the standard `ℤ` setup `CommShift₂Setup.int` that factor is the sign `(-1) ^ (m * n)`. An additive functor commuting with the shift preserves it, so for preadditive `D`, `D'` with additive shift functors, `G.CommShift₂Int` gives the postcomposite a `CommShift₂Int` instance (`Functor.CommShift₂.stacksPostcompInt`).

A comment near the end of the file speaks of `example`s checking four bifunctors of Stacks, Tag 079U by instance search; those examples are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Shift/CommShiftTwoPostcomp.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- Renamed, the source's name being declared elsewhere as well (`licenses/Stacks/STX-RENAMES.tsv.md`): `CategoryTheory.Functor.CommShift₂.postcompInt` is `CategoryTheory.Functor.CommShift₂.stacksPostcompInt` here.
- 4 commands that are not declarations are left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
