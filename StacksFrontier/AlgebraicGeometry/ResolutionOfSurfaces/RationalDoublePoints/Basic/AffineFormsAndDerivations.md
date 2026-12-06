# Auxiliary affine-form and derivation calculations in two variables

Module `StacksFrontier.AlgebraicGeometry.ResolutionOfSurfaces.RationalDoublePoints.Basic.AffineFormsAndDerivations`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

The declarations of the file are private ingredients for the quadratic factorization argument in Tag 0BGD. They compare affine forms (`affineForm`) coefficient by coefficient and identify quadratics with scalar multiples of squares of affine forms when the coefficient identities hold. A derivation sends the square of an ideal into the ideal by the Leibniz rule; this applies to the polynomial partial derivatives.

In characteristic two, there is a derivation detecting a nonsquare in the coefficient field. A derivation of the coefficient field kills squares, and extends to the polynomial ring (`mvPolynomialCoeffDerivation`) killing the variables and acting on a diagonal quadratic coefficientwise. The composite of a derivation with itself (`derivationSquare`) is again a derivation when 2 = 0 because the middle Leibniz term vanishes. Translation by constants in each variable (`translateRingHom`) is an involution in this characteristic. These are algebraic tools for the subsequent factorization, not that factorization itself.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ResolutionOfSurfaces/RationalDoublePoints/Basic/AffineFormsAndDerivations.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 21 declarations of the source file 19 are kept. The 2 left out are not needed by the results for which the extract is made: `MvPolynomial.pderiv_mem_of_mem_pow_two`, `MvPolynomial.translateRingEquiv`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
