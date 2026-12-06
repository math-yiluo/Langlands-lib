# Quadratics in the square of an ideal of colength greater than one

Module `StacksFrontier.AlgebraicGeometry.ResolutionOfSurfaces.RationalDoublePoints.Basic.QuadraticInIdealSquare`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For an ideal I in k[x,y], suppose the quotient has k-rank greater than one and a polynomial of degree at most two in I² has at least one nonzero coefficient. `eq_smul_sq_affineLinear_of_mem_ideal_sq` proves Tag 0BGD: the polynomial is a scalar multiple of the square of an affine linear form. The rank hypothesis also allows quotients of infinite dimension.

Both partial derivatives lie in I, and their linear coefficient vectors have determinant zero by the rank assumption. Away from characteristic two, completing the square with a nonzero diagonal coefficient makes the remaining term constant; its membership in the proper ideal forces it to vanish. In characteristic two the partial derivatives yield less information. The proof instead uses translations, coefficient computations modulo variable squares and derivations over the prime field to rule out nonsquare coefficients in the required factorization.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0BGD](https://stacks.math.columbia.edu/tag/0BGD) | `eq_smul_sq_affineLinear_of_mem_ideal_sq` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ResolutionOfSurfaces/RationalDoublePoints/Basic/QuadraticInIdealSquare.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
