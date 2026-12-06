# Multiplicative comparison of power systems

Module `StacksFrontier.AlgebraicGeometry.GradedSectionRing.PowerSystemComparison`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `S, T` be power systems in a monoidal category and `β : S.gen ≅ T.gen`. `compare` constructs isomorphisms `c_n : S_n ≅ T_n`, through the unit in degree zero and by tensoring `c_n` with `β` and applying the successor identifications in degree `n + 1` (`compare_zero`, `compare_succ`, `tensorHom_compare_comp_succIso`).

`compare_mul` says that multiplying after `c_p ⊗ c_q` agrees with applying `c_(p + q)` after multiplication. The proof inducts on q, using naturality of the right unitor in degree zero and naturality of the associator with the successor identities in the induction step. These statements need no braiding or invertibility hypothesis on the generating objects themselves. The Veronese systems, their comparisons and the comparison of a system with itself, announced in the module docstring, are not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/GradedSectionRing/PowerSystemComparison.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 19 declarations of the source file 7 are kept. The 12 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
