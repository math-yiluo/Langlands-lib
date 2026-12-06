# Profinite topological spaces

Module `StacksFrontier.Topology.Profinite.Defs`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`IsProfiniteStacks X` (Tag 08ZX) says that the topological space X : Type u is homeomorphic to the point of a limit cone of a diagram F : J ⥤ TopCat.{u} of finite discrete spaces, indexed by a small category J : Type u. The index category lives in the universe of X.

`isProfiniteStacks_iff_exists_profinite` shows that this holds exactly when X is homeomorphic to an object of Mathlib's category `Profinite.{u}`, and `isProfiniteStacks_iff_compact_t2_totallyDisconnected` that it holds exactly when X is compact, Hausdorff and totally disconnected, the latter through `exists_profinite_iff_triple`.

For the forward direction (`isProfiniteStacks_to_exists_profinite`), `liftToProfinite` lifts the diagram to `Profinite` and `liftToProfiniteNatIso` identifies its composite with the forgetful functor to `TopCat` with F; the forgetful functor preserves limits, so the limit in `Profinite` is homeomorphic to X. The converse (`exists_profinite_to_isProfiniteStacks`) uses the diagram of discrete quotients of X and Mathlib's `Profinite.asLimit`.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [08ZX](https://stacks.math.columbia.edu/tag/08ZX) | `IsProfiniteStacks` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Profinite/Defs.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
