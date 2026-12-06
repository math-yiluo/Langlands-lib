# Local criteria for geometric irreducibility

Module `StacksFrontier.AlgebraicGeometry.Variety.Geometrically.IrreducibleLocal`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`geometricallyIrreducible_tfae_local` (Tag 038G) gives four equivalent conditions for a scheme X with f : X ⟶ Spec k. It is geometrically irreducible exactly when X is nonempty and the section rings of all nonempty affine opens are geometrically irreducible k-algebras. Equivalently, X is irreducible and one affine open cover has geometrically irreducible section rings. A fourth formulation uses a nonempty, pairwise-intersecting open cover by geometrically irreducible open subschemes.

The proof compares the affine algebra and scheme formulations after extending k. Nonempty opens in an irreducible space meet, and the surjective projection of a field base change preserves nonemptiness of these intersections upstairs. The resulting cover by pairwise-intersecting irreducible opens is irreducible after each field extension. The equivalence keeps the explicit nonemptiness conditions. The module docstring also announces that nonempty open subschemes of a geometrically irreducible scheme are geometrically irreducible, which is not in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [038G](https://stacks.math.columbia.edu/tag/038G) | `geometricallyIrreducible_tfae_local` | equivalent conditions |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Variety/Geometrically/IrreducibleLocal.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 6 declarations of the source file 5 are kept. The 1 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.geometricallyIrreducible_open`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
