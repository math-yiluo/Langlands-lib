# Positive-degree exactness of the Čech complex of localizations

Module `StacksFrontier.RingTheory.CechAcyclicity`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let A be a commutative ring, M an A-module and g : Fin n → A a family. In `Stacks.RingTheory.CechAcyclicity`, `CechTerm M g f p` is the product, over all tuples x : Fin (p+1) → Fin n (repeated indices allowed), of M localized at f · g(x 0) ⋯ g(x p), for an auxiliary element f; f = 1 is the untwisted complex. `cechD` is the signed sum of the restrictions (`resAway`) for deleting an index. If g generates the unit ideal (`hg`), `cech_exact` shows, for every f and p, that every cocycle in degree p+1 is the differential of a cochain in degree p.

After inverting a member gᵢ, prepending that index gives a local primitive (`localPrimitive`, `cechD_localPrimitive`). Clearing denominators (`exists_cechD_eq_pow_smul`) shows that a power of gᵢ times the cocycle is already a boundary before that localization. The finite family allows one common exponent, and the powers still generate the unit ideal, so a linear combination of the boundaries recovers the original cocycle.

The module docstring also announces that the differentials compose to zero; that result is not in the file.

The file cites Tag 01EO, and Tag 0G6K for the related subset-indexed complex.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/CechAcyclicity.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 41 declarations of the source file 33 are kept. The 8 left out are not needed by the results for which the extract is made: `Stacks.RingTheory.CechAcyclicity.cechD_cechD`, `Stacks.RingTheory.CechAcyclicity.cechD_comp_cechD`, `Stacks.RingTheory.CechAcyclicity.predAbove_succAbove_self`, `Stacks.RingTheory.CechAcyclicity.sign_swap`, `Stacks.RingTheory.CechAcyclicity.succAbove_predAbove_self`, `Stacks.RingTheory.CechAcyclicity.succAbove_succ_succAbove`, `Stacks.RingTheory.CechAcyclicity.succAbove_swap`, `Stacks.RingTheory.CechAcyclicity.sum_sum_eq_zero_of_swap`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
