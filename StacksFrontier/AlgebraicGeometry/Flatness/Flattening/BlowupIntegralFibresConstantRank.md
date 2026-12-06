# Reduction of flattening in constant generic fibre rank

Module `StacksFrontier.AlgebraicGeometry.Flatness.Flattening.BlowupIntegralFibresConstantRank`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`AlgebraicGeometry.FlatteningSituation.isSolvable_of_constantRank` proves solvability of a flattening situation with a fixed finite rank r for F locally at each generic point of a fibre over the distinguished open. First an admissible blowup makes the complement of that open the support of an effective Cartier divisor. On affine charts it has a nonzerodivisor equation, so the distinguished open is basic and the affine constant-rank case applies. The given rank is preserved on the distinguished open by transform and restriction. `AlgebraicGeometry.FlatteningSituation.freeOnSurjectiveOpen_local` supplies the gluing of the open-freeness condition from a finite cover by quasi-compact opens of the base, for a strict-transform problem with that same property.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Flatness/Flattening/BlowupIntegralFibresConstantRank.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
