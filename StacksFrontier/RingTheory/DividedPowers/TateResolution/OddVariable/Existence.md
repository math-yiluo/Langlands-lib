# Divided powers after adjoining one odd variable

Module `StacksFrontier.RingTheory.DividedPowers.TateResolution.OddVariable.Existence`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `A` be a strictly graded-commutative `R`-algebra with divided powers `γ` on its positive even part, and let `A⟨T⟩` be the extension by a square-zero variable `T` of degree `d`, with `d` positive and odd.

- `existsUnique_oddVariableDividedPowerStructure`: `A⟨T⟩` has exactly one divided power structure satisfying `IsOddVariableDividedPowerExtension`, that is, for which the inclusion of `A` preserves the divided powers of the positive even part of `A`.
- `oddVariableDividedPowerStructure` is that structure, chosen from the statement above, and `oddVariableDividedPowerStructure_isExtension` records its compatibility with the inclusion.
- `oddVariableDividedPowerStructure_dpow`: for `n ≠ 0`, `x` in the positive even part of `A` and `y` in its odd part, γₙ(x + yT) = γₙ(x) + γₙ₋₁(x)·y·T.

For existence, a private structure built from the candidate operations `canonicalOddDpow` (given by the formula above) is checked against the divided power axioms coordinate by coordinate in the square-zero extension, using the axioms of `γ`, identities between binomial and factorial coefficients, and the sign rules of the twisted module. Uniqueness is `oddVariableDividedPowerStructure_unique`, and the formula then follows from `dpow_inclusion_add_oddFormula`, both from `OddVariable.Uniqueness`.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [09PH](https://stacks.math.columbia.edu/tag/09PH) | `existsUnique_oddVariableDividedPowerStructure` | existence and uniqueness |
| [09PH](https://stacks.math.columbia.edu/tag/09PH) | `oddVariableDividedPowerStructure_dpow` | divided power formula |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/DividedPowers/TateResolution/OddVariable/Existence.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
