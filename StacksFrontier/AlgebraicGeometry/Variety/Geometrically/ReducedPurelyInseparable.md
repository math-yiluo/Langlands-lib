# Geometric reducedness tested by purely inseparable extensions

Module `StacksFrontier.AlgebraicGeometry.Variety.Geometrically.ReducedPurelyInseparable`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let X be a scheme over a field k of positive characteristic p, and x ∈ X. `AlgebraicGeometry.isGeometricallyReducedAt_tfae` equates geometric reducedness at x with each of the following tests: for every finite purely inseparable extension of k, for k^{1/p} (`AdjoinPthRoots k`), or for the perfect closure inside an algebraic closure, all local rings at points above x after base change are reduced.

The reverse implications use the algebra criterion on 𝒪_{X,x}: reducedness of the relevant stalks implies reducedness of the tensor product with the extension field. The conditions concern the points over the specified x, not the whole base-changed scheme.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [035Y](https://stacks.math.columbia.edu/tag/035Y) | `isGeometricallyReducedAt_tfae` |  |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | IV 6.7.7 | `isGeometricallyReducedAt_tfae` | reduced: b), e), f) |
| EGA | IV 4.6.1 | `isGeometricallyReducedAt_tfae` | special case |
| EGA | IV 4.6.12 | `isGeometricallyReducedAt_tfae` | special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Variety/Geometrically/ReducedPurelyInseparable.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 3 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
