# Geometric irreducibility under field extension

Module `StacksFrontier.AlgebraicGeometry.Variety.Geometrically.IrreducibleBaseChange`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a scheme over k and an extension K/k, the scheme is geometrically irreducible over k if and only if its scalar extension is geometrically irreducible over K (`geometricallyIrreducible_iff_baseChange_fieldExtension`, Tag 054P). Stability under base change gives one direction. For the other, use a common overfield of K and any test extension of k, compare iterated base changes and descend irreducibility through the surjective projection to the scheme over the test field.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [054P](https://stacks.math.columbia.edu/tag/054P) | `geometricallyIrreducible_iff_baseChange_fieldExtension` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Variety/Geometrically/IrreducibleBaseChange.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
