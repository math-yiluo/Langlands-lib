# Residue duality for the top Laurent Čech quotient

Module `StacksFrontier.AlgebraicGeometry.ProjectiveSpace.Cohomology.TopDuality`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For `P = R[T₀, …, Tₙ]` over a commutative ring, `residuePairing` is the bilinear pairing on Laurent coefficient families given by the coefficient of `(T₀ ⋯ Tₙ)⁻¹` in the product: a monomial `Tᵉ` pairs with the complementary monomial of exponents `-eᵢ - 1`, which is a polynomial monomial when `eᵢ < 0` for all `i`.

`residueDual` restricts the pairing to the fully negative degree-`d` submodule and the polynomial chart in degree `-d - (n + 1)`. The polynomial exponent vectors in a fixed degree form a finite set (`finite_laurentMonomials_empty`). `topDualEquiv` matches the basis `negativeTwistPartBasis` of fully negative monomials with the dual of the basis `twistChartBasis` of that polynomial chart by the complementary exponent bijection, giving a linear equivalence to the `R`-dual of the chart, for every `d`. `topCechCohomologyDualEquiv` composes it with `topCechCohomologyEquiv` to compute the top Laurent Čech cokernel. This is a pairing in the Laurent model, not a general duality theorem for schemes.

The file does not prove that `topDualEquiv` is the map `residueDual` given by the pairing, although the docstrings say so; the module docstring also announces versions with the dual of `MvPolynomial.homogeneousSubmodule`, which are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ProjectiveSpace/Cohomology/TopDuality.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 21 declarations of the source file 9 are kept. The 12 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
