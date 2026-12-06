# A uniform bound on fibre dimensions

Module `StacksFrontier.AlgebraicGeometry.Morphisms.FibreDimension.Bounded`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`AlgebraicGeometry.exists_topologicalKrullDimAt_le` bounds the local topological Krull dimension at each point of a scheme locally of finite type over a field by some natural number. An affine neighbourhood gives a finite type algebra over the field, whose Krull dimension provides a bound.

For f : X ⟶ Y locally of finite type and quasi-compact, with Y quasi-compact, `exists_topologicalKrullDim_fiber_le` gives one n ∈ ℕ such that the topological Krull dimension of X_y is at most n for every y ∈ Y. The open loci in X where local fibre dimension is at most \(n\) exhaust \(X\); a finite subcover gives a uniform bound. The dimension of each whole fibre is the supremum of its local topological dimensions.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0A3V](https://stacks.math.columbia.edu/tag/0A3V) | `exists_topologicalKrullDim_fiber_le` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Morphisms/FibreDimension/Bounded.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
