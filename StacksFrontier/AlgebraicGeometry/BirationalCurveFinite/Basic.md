# Closed points in dimension at most one

Module `StacksFrontier.AlgebraicGeometry.BirationalCurveFinite.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

On a scheme of topological Krull dimension at most one, every point that is not the generic point of a one-dimensional irreducible component (not in `genericPointsOne X`) is closed (`isClosed_singleton_of_notMem_genericPointsOne`). If the point is generic but its component is not one-dimensional, its closure has dimension zero, so the point has no other specialization and its closure is the point. If it is not generic, its closure contains no irreducible component, and the library's lemma for closed sets with that property under the dimension bound applies.

`topologicalKrullDim_le_zero_of_quasiSober_of_t1Space` shows that a quasi-sober `T1` space has topological Krull dimension at most zero, since each irreducible closed subset is the closure of a point, hence a singleton. Consequently `isDiscrete_of_forall_isClosed_singleton`: in a Noetherian scheme, a closed subset all of whose points are closed is finite, hence discrete.

The module docstring also announces that a morphism of proper curves over a field that is bijective on the generic points of one-dimensional components has discrete fibres and is finite; neither is in the file.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | II 7.4.3 | `isClosed_singleton_of_notMem_genericPointsOne` | partial |
| EGA | I 6.2.2 | `isDiscrete_of_forall_isClosed_singleton` | more general |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/BirationalCurveFinite/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 7 declarations of the source file 3 are kept. The 4 left out are not needed by the results for which the extract is made: `Stacks.AlgebraicGeometry.BirationalCurveFinite.isDiscrete_preimage_singleton`, `Stacks.AlgebraicGeometry.BirationalCurveFinite.isFinite_of_bijOn_genericPointsOne`, `Stacks.AlgebraicGeometry.BirationalCurveFinite.isProper_of_comp_eq`, `Stacks.AlgebraicGeometry.BirationalCurveFinite.preimage_singleton_subset_genericPointsOne`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 2 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
