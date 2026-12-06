# Quasi-finiteness at a point and fibre dimension

Module `StacksFrontier.AlgebraicGeometry.Morphisms.FibreDimension.QuasiFinite`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For f : X ⟶ S locally of finite type, `AlgebraicGeometry.quasiFiniteAt_iff_fiberDimensionAt_eq_zero` equates quasi-finiteness at x with local topological dimension zero in the fibre over f(x) at x. Quasi-finiteness at x is equivalent to isolation of the point in its fibre, and the fibre is locally Noetherian, where isolation and zero local dimension agree.

The module docstring also announces the global characterization of locally quasi-finite morphisms by relative dimension zero; the file does not contain it.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0397](https://stacks.math.columbia.edu/tag/0397) | `quasiFiniteAt_iff_fiberDimensionAt_eq_zero` | pointwise characterization |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Morphisms/FibreDimension/QuasiFinite.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 4 declarations of the source file 2 are kept. The 2 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.equidimensional_of_discreteTopology`, `AlgebraicGeometry.locallyQuasiFinite_iff_relativeDimension_zero`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
