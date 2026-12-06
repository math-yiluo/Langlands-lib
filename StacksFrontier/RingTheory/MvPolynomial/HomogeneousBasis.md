# Monomial basis for homogeneous polynomials

Module `StacksFrontier.RingTheory.MvPolynomial.HomogeneousBasis`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a commutative ring `R`, a type of variables `σ` and `n : ℕ`, `MvPolynomial.homogeneousSubmoduleEquivFinsupp` identifies the degree-`n` homogeneous part of `MvPolynomial σ R` with the finitely supported coefficient families on the exponents `d : σ →₀ ℕ` of total degree `n`. The forward map reads the coefficient of `X^d` (`homogeneousSubmoduleEquivFinsupp_apply`); the inverse sends the family supported at `d` with value `r` to `r·X^d` (`coe_homogeneousSubmoduleEquivFinsupp_symm_single`). `basisHomogeneousSubmodule` transports the standard basis along this equivalence, and `coe_basisHomogeneousSubmodule_apply` evaluates it at `d` as the monic monomial `X^d`. The variables need not be finite.

The module docstring also announces the freeness and finiteness instances, a coefficient formula and the coordinates of the basis; these are not in the file.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 7 XXII 4.0 | `homogeneousSubmoduleEquivFinsupp` |  |
| SGA | 7 XXII 4.0 | `coe_homogeneousSubmoduleEquivFinsupp_symm_single` | partial |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/MvPolynomial/HomogeneousBasis.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 10 declarations of the source file 5 are kept. The 5 left out are not needed by the results for which the extract is made: `MvPolynomial.basisHomogeneousSubmodule_repr_apply`, `MvPolynomial.coeff_coe_homogeneousSubmoduleEquivFinsupp_symm`, `MvPolynomial.instFiniteHomogeneousSubmodule`, `MvPolynomial.instFreeHomogeneousSubmodule`, `MvPolynomial.repr_basisHomogeneousSubmodule`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 2 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
