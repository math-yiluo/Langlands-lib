# Transporting the divided power operation to an even extension

Module `StacksFrontier.RingTheory.DividedPowers.TateResolution.EvenVariableDividedPowers.Transport`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let A be a strictly graded-commutative graded R-algebra with a `DividedPowerStructure` γ on its positive even part, and d even and positive. The one public result is `DividedPowers.TateResolution.positiveEvenPart_inter_grade_zero_eq_zero`: in any graded R-algebra, an element of the positive even part that lies in degree 0 is zero.

The other declarations are private. They transport the canonical divided powers of the one-variable divided power polynomial algebra over the even part of A to the positive even part of the algebra obtained by adjoining a variable T of degree d, and extend the result by zero to an operation on that whole algebra. They compute this operation on constants (where it is γ), on monomials aT⁽ⁱ⁾ with a even and i > 0 (giving c · aⁿ T⁽ⁿⁱ⁾ with c = (ni)!/(n!(i!)ⁿ)), and on positive even homogeneous elements, whose degree it multiplies by n. For products of two odd homogeneous elements they show membership in the positive even part, that two such products sharing a factor multiply to zero, and that in any divided power ideal γₙ(a + b) = 0 for n > 1 when a b = 0 and γₙ(a) = γₙ(b) = 0 for n > 1.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/DividedPowers/TateResolution/EvenVariableDividedPowers/Transport.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 24 declarations of the source file 20 are kept. The 4 left out are not needed by the results for which the extract is made: `DividedPowers.TateResolution.evenExtensionDividedPowers_dpow_variable`, `DividedPowers.TateResolution.evenExtensionDpow_mem`, `DividedPowers.TateResolution.evenPartDividedPowers`, `DividedPowers.TateResolution.extensionDividedPowersOfStructure`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
