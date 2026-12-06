# Monomial bases for the homogeneous pieces

Module `StacksFrontier.RingTheory.DividedPowers.TateResolution.GradedBasis`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let G be a graded divided power polynomial presentation (`GradedDividedPowerPolynomial`) of a graded algebra A, with divided powers γ, over a coefficient R-algebra P through ι : P → A. Names are in `DividedPowers.TateResolution.GradedDividedPowerPolynomial`.

- `Variable` indexes all adjoined variables, of degree `varDegree j` > 0. An exponent vector ν : `Variable →₀ ℕ` is `IsAdmissible` when ν j ≤ 1 at every variable of odd degree; its `weight` is Σ ν j · deg j, and `Monomials n` indexes the admissible vectors of weight n.
- `variablePower j k` is the k-th power of the variable if its degree is odd and its k-th divided power under γ if even. Given a linear order on the variables, `monomial ν` is the product of the `variablePower j (ν j)` over the support of ν in that order; `monomial_mem_grade` puts it in degree `weight ν`.
- `odd_decomposition` and `even_decomposition`: adjoining one variable of degree d to a finite stage writes each element of degree n of the new stage uniquely as a + b·T (odd d, b present only for n ≥ d), respectively as Σ_{kd ≤ n} a_k·T⁽ᵏ⁾ (even d), with each coefficient in degree n − kd of the old stage.
- `stageGrade_le_repSubmodule` and `eq_zero_of_monomialSumMap_eq_zero` give spanning and linear independence of the monomials over P in each finite stage, by induction on the stage; `exists_monomialSumMap_eq` and `eq_zero_of_monomialSumMap_eq_zero_of_mem_monomialSet` pass to all of A.
- `gradeEquiv n` is the resulting R-linear equivalence from `Monomials n →₀ P` to the degree-n piece, sending c to Σ monomial ν · ι(c ν) (`gradeExpansion_bijective`).
- `free_grade`: if P is free over R, each homogeneous piece of A is free over R; a linear order on the variables is chosen internally.

The module docstring also lists finiteness of the monomials of each degree and module finiteness of the homogeneous pieces; the file does not contain these results.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [09PN](https://stacks.math.columbia.edu/tag/09PN) | `free_grade` | freeness of the homogeneous pieces |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/DividedPowers/TateResolution/GradedBasis.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 74 declarations of the source file 63 are kept. The 11 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
