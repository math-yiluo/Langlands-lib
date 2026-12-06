# Delta-dimension over a normalized Jacobson base

Module `StacksFrontier.AlgebraicGeometry.Chow.Setup.JacobsonDimension`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let C be a `ChowSituation` with Jacobson base and dimension function zero on all closed points. If `f : X ⟶ C.S` is locally of finite type, `relativeDimension_eq_zero_of_isClosed` gives zero at each closed x: its image is closed and the residue field extension is finite. Since X is Jacobson, every point x specializes to a closed point of the closure of {x}, and the relative dimension is the function of a dimension function on X (`relativeDimension_isDimensionFunction`), which strictly decreases along that specialization; this gives `relativeDimension_nonneg`.

For a closed immersion `i : Z ⟶ X` with Z integral and generic point `ξ`, `topologicalKrullDim_eq_relativeDimension_toNat` identifies `dim Z` with the relative dimension at `i(ξ)` converted to a natural number. The dimension function pulls back along the closed embedding, which preserves immediate specializations. It is nonnegative and vanishes at a closed point in Z. Its generic value bounds chain length above by strict decrease, and stepping along immediate specializations to a point of value zero attains the bound.

The module docstring also announces that this dimension equals the dimension of the local ring of Z at any closed point; that result is not in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [02QO](https://stacks.math.columbia.edu/tag/02QO) | `relativeDimension_nonneg` | nonnegativity of the relative dimension |
| [02QO](https://stacks.math.columbia.edu/tag/02QO) | `topologicalKrullDim_eq_relativeDimension_toNat` | relative dimension equals the dimension of the closed subscheme |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Chow/Setup/JacobsonDimension.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 12 declarations of the source file 9 are kept. The 3 left out are not needed by the results for which the extract is made: `Stacks.Chow.dimensionFunctionIci`, `Stacks.Chow.topologicalKrullDim_eq_ringKrullDim_stalk_of_dimensionFunction`, `Stacks.Chow.topologicalKrullDim_eq_ringKrullDim_stalk_of_isClosed`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- The one reference to EGA or SGA that the source writes as an attribute of that library belongs to a declaration left out.
