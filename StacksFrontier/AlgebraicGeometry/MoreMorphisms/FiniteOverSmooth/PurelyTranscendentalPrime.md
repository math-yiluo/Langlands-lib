# Purely transcendental residue fields of coordinate primes

Module `StacksFrontier.AlgebraicGeometry.MoreMorphisms.FiniteOverSmooth.PurelyTranscendentalPrime`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a polynomial ring over a domain, its fraction field is purely transcendental over the fraction field of the coefficient domain with the specified compatible scalar action (`purelyTranscendental_of_isFractionRing_mvPolynomial`); `purelyTranscendental_of_ringEquiv_mvPolynomial` allows a ring isomorphic to such a polynomial ring. For a prime P of a coefficient ring, extend P to the polynomial ring and add the variables in a chosen subset. The quotient is the polynomial ring in the remaining variables over the coefficient ring modulo P, obtained by reducing coefficients and setting the chosen variables to zero. Hence the ideal contracts to P (`MvPolynomial.comap_C_mapC_sup_span_X_image`, which does not need P prime) and is prime (`MvPolynomial.isPrime_mapC_sup_span_X_image`). Its residue field is purely transcendental over the residue field of P for any scalar action compatible with the constants (`MvPolynomial.purelyTranscendental_residueField_mapC_sup_span_X_image`, the residue-field input of Tag 052E).

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/MoreMorphisms/FiniteOverSmooth/PurelyTranscendentalPrime.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
