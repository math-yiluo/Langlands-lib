# Smooth algebras are syntomic

Module `StacksFrontier.RingTheory.Smooth.Syntomic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`Algebra.Smooth.syntomic`: a smooth `R`-algebra `S` is syntomic (`Algebra.Syntomic R S`). Flatness and finite presentation come with smoothness; the remaining condition, that every fibre `κ(p) ⊗_R S` is a local complete intersection over `κ(p)`, holds because the fibre is smooth over the field `κ(p)` (`isLocalCompleteIntersection_of_smooth`, Lemma 00T5).

The module docstring also announces a cover of `Spec S` by standard opens `D(g)` with `S_g` standard smooth over `R`; the file does not state it.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Smooth/Syntomic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 2 declarations of the source file 1 are kept. The 1 left out are not needed by the results for which the extract is made: `Algebra.Smooth.exists_span_eq_top_isStandardSmooth_and_syntomic`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
