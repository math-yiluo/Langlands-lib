# Geometric reducedness before and after extending the base field

Module `StacksFrontier.AlgebraicGeometry.Variety.Geometrically.ReducedBaseChange`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let X be a scheme over a field k and k'/k any field extension. For a point x' ∈ X_{k'} above x ∈ X, `AlgebraicGeometry.isGeometricallyReducedAt_iff_baseChange_fieldExtension` equates geometric reducedness at these two points. `geometricallyReduced_iff_baseChange_fieldExtension` globalizes this to geometric reducedness of the structural morphisms, using surjectivity of X_{k'} → X.

Ascent compares iterated base changes. For descent in characteristic zero, flatness gives injective local ring maps and the base field is perfect, so reducedness of the stalk suffices. In positive characteristic one tests finite purely inseparable extensions of k. A common extension with k' supplies a reduced stalk above x', and flat descent gives reducedness at the unique point over x in each test. No finite-type hypothesis on X is used.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0384](https://stacks.math.columbia.edu/tag/0384) | `isGeometricallyReducedAt_iff_baseChange_fieldExtension` | pointwise equivalence |
| [0384](https://stacks.math.columbia.edu/tag/0384) | `geometricallyReduced_iff_baseChange_fieldExtension` | global equivalence |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | IV 4.6.10 | `isGeometricallyReducedAt_iff_baseChange_fieldExtension` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Variety/Geometrically/ReducedBaseChange.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
