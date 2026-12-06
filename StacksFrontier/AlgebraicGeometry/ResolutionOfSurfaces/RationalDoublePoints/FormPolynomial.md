# Quadratic form polynomials and chart dehomogenization

Module `StacksFrontier.AlgebraicGeometry.ResolutionOfSurfaces.RationalDoublePoints.FormPolynomial`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Over a commutative ring, a matrix of coefficients gives the quadratic polynomial `quadraticFormPoly a` = ∑ᵢⱼ aᵢⱼ XᵢXⱼ, homogeneous of degree two (`isHomogeneous_quadraticFormPoly`). The construction commutes with a map of coefficient rings (`map_quadraticFormPoly`), and evaluation gives the corresponding sum of products (`aeval_quadraticFormPoly`). The algebra map `dehomogenizeFirst` sends the first variable to 1 and the variable of index p + 1 to the variable of index p. In three variables with an upper triangular coefficient matrix, `dehomogenizeFirst_quadraticFormPoly_fin_three` expands the image as the two-variable polynomial a₁₁ + a₁₂y₂ + a₁₃y₃ + a₂₂y₂² + a₂₃y₂y₃ + a₃₃y₃².

The module docstring also announces results on the coefficients of the form, its nonvanishing, the relation ideal of a rational double point and superficiality of a good coordinate; these are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ResolutionOfSurfaces/RationalDoublePoints/FormPolynomial.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 21 declarations of the source file 10 are kept. The 11 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
