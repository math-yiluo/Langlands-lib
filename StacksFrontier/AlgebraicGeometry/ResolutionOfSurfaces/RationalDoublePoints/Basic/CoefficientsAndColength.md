# Private coefficient and colength calculations for quadratics

Module `StacksFrontier.AlgebraicGeometry.ResolutionOfSurfaces.RationalDoublePoints.Basic.CoefficientsAndColength`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

The private lemmas of the file reduce polynomials in k[x,y] modulo (x²,y²) to combinations of 1, x, y and xy. Low-degree coefficient formulas give the diagonal quadratic coefficients of products of polynomials with zero constant coefficient. They are used to control elements of the square of an ideal when its elements have zero constant term and linear parts satisfying a common proportionality relation.

The variable ideal is maximal, and any proper ideal containing x² and y² lies in it. If the quotient by an ideal has k-rank greater than one, the ideal cannot contain two affine forms with linearly independent linear parts: those forms would make both variables scalars in the quotient. The remaining calculations compute the two partial derivatives of a general quadratic and provide a characteristic-two derivation argument for square coefficients. These results are private inputs to the factorization in Tag 0BGD.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ResolutionOfSurfaces/RationalDoublePoints/Basic/CoefficientsAndColength.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 29 declarations of the source file 27 are kept. The 2 left out are not needed by the results for which the extract is made: `MvPolynomial.pderiv_one_quadratic`, `MvPolynomial.pderiv_zero_quadratic`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
