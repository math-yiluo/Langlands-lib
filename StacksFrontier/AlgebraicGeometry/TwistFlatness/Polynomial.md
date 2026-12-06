# Degree-one generation of a polynomial ring

Module `StacksFrontier.AlgebraicGeometry.TwistFlatness.Polynomial`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`adjoin_degree_one_homogeneousSubmodule`: for any type `ι` and commutative ring `K`, the polynomial ring `MvPolynomial ι K` graded by total degree (the `GradedRing` structure on `MvPolynomial.homogeneousSubmodule ι K` is an instance argument) is generated as an algebra over its degree-zero component by its degree-one component. The proof is by induction on polynomials: each variable belongs to degree one, and the coefficient ring maps into degree zero. Since constants and variables generate the polynomial ring, the subalgebra spanned by the degree-one generators is the entire ring.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/TwistFlatness/Polynomial.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
