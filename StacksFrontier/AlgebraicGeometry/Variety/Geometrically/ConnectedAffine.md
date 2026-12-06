# Geometric connectedness of an affine scheme

Module `StacksFrontier.AlgebraicGeometry.Variety.Geometrically.ConnectedAffine`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a k-algebra A over a field, the affine scheme Spec A is geometrically connected over k exactly when A is a geometrically connected k-algebra (`geometricallyConnected_spec_iff`). After extension to any field over k, the affine pullback is the spectrum of the scalar-extension tensor product. The scheme and algebra conditions therefore test connectedness of the same spaces. This is Tag 0386.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0386](https://stacks.math.columbia.edu/tag/0386) | `geometricallyConnected_spec_iff` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Variety/Geometrically/ConnectedAffine.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
