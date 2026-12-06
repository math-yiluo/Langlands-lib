# Additive pullback of module sheaves on ringed spaces

Module `StacksFrontier.Homology.KFlat.Pullback`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a morphism of ringed spaces, `modulePullback` gives pullback of module sheaves using the underlying sheaves of rings used in the tensor construction. It is additive, as recorded by `modulePullback_additive`. This is a module-category functor and does not assert preservation of K-flatness or define its derived pullback. The module docstring also cites the `rfl` equations `ringSheaf_eq` and `modulePullback_eq_modulePullback`; they are not in the file.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | IV 2.1.4 | `modulePullback` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Homology/KFlat/Pullback.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 7 declarations of the source file 2 are kept. The 5 left out are not needed by the results for which the extract is made: `StacksDraft.KFlat.modulePullback_eq_modulePullback`, `StacksDraft.KFlat.modulePushforward`, `StacksDraft.KFlat.modulePushforward_additive`, `StacksDraft.KFlat.modulePushforward_eq_modulePushforward`, `StacksDraft.KFlat.ringSheaf_eq`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
