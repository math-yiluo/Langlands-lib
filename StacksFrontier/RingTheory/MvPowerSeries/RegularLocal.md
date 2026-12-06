# The variable ideal and Krull dimension of power series rings

Module `StacksFrontier.RingTheory.MvPowerSeries.RegularLocal`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a commutative ring R and n formal variables, `MvPowerSeries.span_X_eq_ker_constantCoeff` identifies the ideal of the variables with the kernel of the constant coefficient map. Induction on n splits off one variable, expressing a series with zero constant term as a series in the remaining variables with zero constant term plus a multiple of the separated variable.

`ringKrullDim_add_le_mvPowerSeries` gives the lower bound dim R + n ≤ dim R⟦x₁,…,xₙ⟧. It uses the one-variable dimension inequality and the equivalence splitting off one variable. Neither result assumes that R is a field. The regular-local assertion announced in the module docstring is not in this file.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | 0 17.1.4 | `ringKrullDim_add_le_mvPowerSeries` | more general |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/MvPowerSeries/RegularLocal.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 4 declarations of the source file 2 are kept. The 2 left out are not needed by the results for which the extract is made: `isRegularLocalRing_mvPowerSeries`, `maximalIdeal_mvPowerSeries_eq_span_X`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above; the source's other one belongs to a declaration left out.
