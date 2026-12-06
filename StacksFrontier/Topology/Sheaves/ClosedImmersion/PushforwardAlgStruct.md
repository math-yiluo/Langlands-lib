# Final objects of a type of algebraic structure

Module `StacksFrontier.Topology.Sheaves.ClosedImmersion.PushforwardAlgStruct`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

The file holds one definition. For a type of algebraic structure S (an `AlgebraicStructureType`: a category `S.C` with a faithful functor `S.F` to sets, see `StacksFrontier.Topology.Sheaves.AlgebraicStructure.Defs`), the structure `AlgebraicStructureType.WithFinal S` consists of an object `zero` of `S.C`, a proof `isTerminal` that it is terminal, and `fZeroUnique`, a `Unique` structure on the set `S.F.obj zero`. It is declared outside the namespace `Stacks` so that `S.WithFinal` resolves by dot notation.

The file proves nothing. Its module docstring announces the two statements of Tag 00AH for sheaves with values in such an S along the inclusion of a closed subset Z ⊆ X: the pushforward is fully faithful, and its essential image consists of the sheaves whose stalks at points outside Z are isomorphic to `zero`. Neither is in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/ClosedImmersion/PushforwardAlgStruct.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 20 declarations of the source file 6 are kept. The 14 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
