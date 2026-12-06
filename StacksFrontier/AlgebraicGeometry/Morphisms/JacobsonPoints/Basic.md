# Finite-type points in locally closed subsets of schemes

Module `StacksFrontier.AlgebraicGeometry.Morphisms.JacobsonPoints.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a scheme S, `Scheme.finiteTypePoints` is the set of s for which `Spec κ(s) → S` is of finite type. A point closed in an affine open neighbourhood has this property: there its residue-field morphism has closed image and the residue extension is the identity.

`inter_finiteTypePoints_nonempty` finds such a point in any nonempty locally closed subset `T = U ∩ closure(T)`. Take an affine neighbourhood inside U of any `x ∈ T` and specialize its prime to a maximal ideal there; the resulting point remains in `closure(T)` and is closed in that affine neighbourhood. `closure_inter_finiteTypePoints` applies this to `T ∩ U` for a closed T and an open U meeting it, proving that finite-type points are dense in every closed subset. The points obtained need not be closed in S itself, and no Jacobson hypothesis is imposed.

The behaviour under morphisms locally of finite type and the description by closed points of open subschemes, which the module docstring announces, are not in this file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [02J1](https://stacks.math.columbia.edu/tag/02J1) | `Scheme.finiteTypePoints` | finite_type_points_set |
| [02J4](https://stacks.math.columbia.edu/tag/02J4) | `inter_finiteTypePoints_nonempty` | locally closed subsets |
| [02J4](https://stacks.math.columbia.edu/tag/02J4) | `closure_inter_finiteTypePoints` | closed subsets |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Morphisms/JacobsonPoints/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 11 declarations of the source file 4 are kept. The 7 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.Scheme.finiteTypePoints_eq_iUnion_affineOpens`, `AlgebraicGeometry.Scheme.finiteTypePoints_eq_iUnion_closedPoints`, `AlgebraicGeometry.Scheme.finiteTypePoints_eq_iUnion_opens`, `AlgebraicGeometry.finiteTypePoint_of_closed_in_open`, `AlgebraicGeometry.image_finiteTypePoints_eq`, `AlgebraicGeometry.isFiniteTypePoint_of_locallyOfFiniteType_specField`, `AlgebraicGeometry.mapsTo_finiteTypePoints`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
