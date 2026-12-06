# Systems of scheme-theoretic images over a limit

Module `StacksFrontier.AlgebraicGeometry.Limits.FiniteTypeSystem`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a directed inverse system of Noetherian schemes with affine transitions and limit S, a `GoodDiagram` for X ⟶ S supplies a finite-type stage model into whose pullback X embeds as a closed subscheme. The lemmas `quasiCompact_toLimit`, `locallyOfFiniteType_toLimit` and `quasiSeparated_toLimit` deduce the corresponding properties of X ⟶ S. The constructions `stageMap` and `imageSystem` take scheme-theoretic images at stages above the model; these have affine transition maps. The cone `imageCone` has apex X, and its legs are scheme-theoretically dominant when X ⟶ S is quasi-compact.

For a map f : X ⟶ Y over S, `MorphismAt` records compatible maps between the two image systems on a common tail that lie over each base stage and induce f on the cone legs. With quasi-compact quasi-separated locally finite type structure maps, good diagrams, and the source image cone a limit, `exists_morphismAt_of_isLimit` descends the map to a model of Y and factors the induced maps through the target stage images using scheme-theoretic dominance. The theorem `eventually_eq_morphismAt_of_isLimit` shows any two such descents agree after a further stage on the given common tail. It descends equality of the maps to the target model and then uses the two pullback projections; the target image cone need not be a limit.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Limits/FiniteTypeSystem.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- Renamed, the source's name being declared elsewhere as well (`licenses/Stacks/STX-RENAMES.tsv.md`): `AlgebraicGeometry.Scheme.Hom.ker_toImage` is `AlgebraicGeometry.Scheme.Hom.stacks_ker_toImage` here.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
