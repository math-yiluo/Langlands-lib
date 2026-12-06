# Divided-power coefficients and the even coefficient ring

Module `StacksFrontier.RingTheory.DividedPowers.TateResolution.EvenVariableDividedPowers.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`DividedPowers.TateResolution.dividedPowerMonomialCoefficient n i` is the natural number (ni)! / (n!(i!)ⁿ) (natural-number division), the coefficient that the composition axiom forces in γₙ(T⁽ⁱ⁾); it is not 1 in general, unlike the formula printed in Tag 09PI (already γ₂(T⁽²⁾) = 3T⁽⁴⁾). `DividedPowers.TateResolution.evenPart_pow_mem`: for a graded R-algebra (A, 𝒜), powers of elements of the even part lie in the even part.

Private auxiliaries make the even part of a strictly graded-commutative A a commutative subalgebra, the positive even part an ideal of it, and turn a graded `DividedPowerStructure` γ into ordinary Mathlib divided powers on that ideal.

The module docstring also lists the divided power formulas for monomials and polynomials of the even-variable algebra and the description of its positive even part; the file does not contain them.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/DividedPowers/TateResolution/EvenVariableDividedPowers/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 34 declarations of the source file 8 are kept. The 26 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
