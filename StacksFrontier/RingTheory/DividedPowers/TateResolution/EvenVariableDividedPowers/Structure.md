# Extending divided powers through one even variable

Module `StacksFrontier.RingTheory.DividedPowers.TateResolution.EvenVariableDividedPowers.Structure`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let A be a strictly graded-commutative graded R-algebra with a `DividedPowerStructure` γ on its positive even part, and d an even positive degree (`Fact (Even d)`, `0 < d`). `DividedPowers.TateResolution.evenVariableDividedPowerStructure d hd γ` is a `DividedPowerStructure` on `EvenVariableAlgebra.grade 𝒜 d`, the algebra obtained by adjoining a divided power variable T of degree d. Its operation is transported from the divided power polynomial model over the even part of A and extended by zero off the positive even part; this gives every axiom except the one on products of two odd homogeneous elements, which is proved separately by expanding such products into monomials, whose products have square zero, so that all divided powers of index greater than one vanish.

- `dpow_coeffEmbedding`: on a positive even x of A, γₙ of the constant x is the constant γₙ(x).
- `dpow_monomial_one`: for i > 0, γₙ(T⁽ⁱ⁾) = c · T⁽ⁿⁱ⁾ with c = `dividedPowerMonomialCoefficient n i` = (ni)!/(n!(i!)ⁿ).

The module docstring also lists a multinomial expansion formula, a formula for adding a constant coefficient and a uniqueness theorem; the file does not contain them.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [09PI](https://stacks.math.columbia.edu/tag/09PI) | `evenVariableDividedPowerStructure` | even_variable_divided_powers |
| [09PI](https://stacks.math.columbia.edu/tag/09PI) | `dpow_coeffEmbedding` | even_variable_divided_powers |
| [09PI](https://stacks.math.columbia.edu/tag/09PI) | `dpow_monomial_one` | even_variable_divided_powers |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/DividedPowers/TateResolution/EvenVariableDividedPowers/Structure.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 12 declarations of the source file 8 are kept. The 4 left out are not needed by the results for which the extract is made: `DividedPowers.TateResolution.coeff_even_and_mem_positiveEvenPart`, `DividedPowers.TateResolution.dpow_coeff_add_positive`, `DividedPowers.TateResolution.dpow_positivePolynomial`, `DividedPowers.TateResolution.evenVariableDividedPowerStructure_unique`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
