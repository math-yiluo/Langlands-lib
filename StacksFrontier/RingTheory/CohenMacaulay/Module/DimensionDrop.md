# Dimension drops and regular sequences on Cohen–Macaulay modules

Module `StacksFrontier.RingTheory.CohenMacaulay.Module.DimensionDrop`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a finite nonzero Cohen–Macaulay module with support dimension d over a Noetherian local ring, the theorem `cohenMacaulay_dimDrop_isRegular` recognizes regular sequences numerically. A list of c elements in the maximal ideal, with c≤d and quotient support dimension d−c, is regular on the module.

The one-element step uses the associated primes: if the element lies in one, the quotient cannot have support dimension one less. Regularity then gives the depth drop by one, and the quotient remains Cohen–Macaulay when its support dimension drops by one as well. Bounds on the dimension of successive quotients and comparison of iterated and simultaneous quotients allow the one-element step to be applied along the list. By `supportDim_quotSMulTop_le_of_avoid_minimalPrimes`, an element avoiding every minimal prime of the annihilator lowers a support dimension e ≥ 1 to at most e − 1.

The module docstring also announces that a regular sequence of length equal to the depth is maximal; that result is not in the file.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | 0 16.3.4 | `cohenMacaulay_supportDim_quotient_ge_of_associatedPrime` | special case |
| EGA | 0 16.3.4 | `stacks00N5_step` | necessity, special case |
| EGA | 0 16.5.5 | `stacks00N5_step` | Implication b) ⇒ a) |
| EGA | 0 16.5.6 | `stacks00N5_step` | b⇒a for r = 1 |
| EGA | 0 16.4.6 | `depthSup_eq_depthSup_quotSMulTop_add_one` |  |
| SGA | 2 III 2.5 | `depthSup_eq_depthSup_quotSMulTop_add_one` | special case |
| SGA | 2 XII 3.4 | `depthSup_eq_depthSup_quotSMulTop_add_one` | more general |
| EGA | 0 16.4.6 | `depth_le_depth_quotSMulTop_succ` | (ii) |
| SGA | 2 III 2.5 | `depth_le_depth_quotSMulTop_succ` | partial |
| SGA | 2 X 2.1 | `depth_le_depth_quotSMulTop_succ` | partial |
| SGA | 2 XII 3.4 | `depth_le_depth_quotSMulTop_succ` | partial |
| EGA | 0 16.3.4 | `isRegular_of_cm_dimDrop_engine` | necessity, special case |
| EGA | 0 16.5.5 | `isRegular_of_cm_dimDrop_engine` | Implication b) ⇒ a) |
| EGA | 0 16.5.6 | `isRegular_of_cm_dimDrop_engine` | b⇒a |
| EGA | 0 16.5.7 | `isRegular_of_cm_dimDrop_engine` | partial |
| EGA | 0 16.3.4 | `cohenMacaulay_dimDrop_isRegular` | necessity, special case |
| EGA | 0 16.5.5 | `cohenMacaulay_dimDrop_isRegular` | Implication b) ⇒ a) |
| EGA | 0 16.5.6 | `cohenMacaulay_dimDrop_isRegular` | b⇒a |
| EGA | 0 16.5.7 | `cohenMacaulay_dimDrop_isRegular` | partial |
| EGA | 0 16.1.2 | `supportDim_quotSMulTop_le_of_avoid_minimalPrimes` | special case |
| EGA | 0 16.2.3.1 | `supportDim_quotSMulTop_le_of_avoid_minimalPrimes` | clause (ii), local case |
| EGA | 0 16.3.4 | `supportDim_quotSMulTop_le_of_avoid_minimalPrimes` | sufficiency |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/CohenMacaulay/Module/DimensionDrop.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 29 declarations of the source file 28 are kept. The 1 left out are not needed by the results for which the extract is made: `maximal_of_length_eq_depth`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 22 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
