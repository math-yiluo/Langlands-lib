# The sole cohomology module of a dualizing complex

Module `StacksFrontier.RingTheory.Dualizing.ConcentratedDualizingModule`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

- `Dualizing.isMaximalCohenMacaulay_homology_of_concentrated` (Stacks Tag 0AWS, last clause, with no normalization assumed): if a dualizing complex `K` over a Noetherian local ring `A` has `Hⁱ(K) = 0` for all `i ≠ n`, then `Hⁿ(K)` is a maximal Cohen–Macaulay `A`-module.
- `Dualizing.exists_not_isZero_homology`: a dualizing complex over a Noetherian local ring has some nonzero cohomology module (its normalized shift is nonzero in degree `-depth A`, Stacks Tag 0AWR).
- `Dualizing.homologyShiftObjIsoOfEq`: `Hⁱ(K[m]) ≅ Hʲ(K)` when `m + i = j`.

The main proof takes the normalizing shift `K[-m]`, which is concentrated in degree `n + m`. That makes `A` Cohen–Macaulay and `K[-m]` isomorphic to its dualizing module placed in degree `-dim A`; since `K[-m]` has a nonzero cohomology module, `n + m = -dim A`, and `Hⁿ(K)` is identified with the dualizing module of `K[-m]`, which is maximal Cohen–Macaulay.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Dualizing/ConcentratedDualizingModule.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
