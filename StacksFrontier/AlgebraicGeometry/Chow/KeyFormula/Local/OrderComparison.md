# Order of a nonzero element of a codimension-one local ring

Module `StacksFrontier.AlgebraicGeometry.Chow.KeyFormula.Local.OrderComparison`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let X be integral and locally Noetherian, ξ a point of coheight one and b a nonzero element of its local ring. If `Ring.ord` of b is the finite natural number n, `ord_algebraMap_eq_ringOrd` gives order n at ξ for b viewed in the function field. The local ring has dimension one and embeds in its fraction field, the function field of X. The proof identifies the order at ξ with the fractional order and uses the agreement of fractional and ring orders on the nonzero element b. The result takes the finite ring order as a hypothesis.

The module docstring also announces the comparison for quotients and for the order of vanishing of a meromorphic section of an invertible module; these results are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Chow/KeyFormula/Local/OrderComparison.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 6 declarations of the source file 2 are kept. The 4 left out are not needed by the results for which the extract is made: `Stacks.Chow.exists_ringOrd_presentation`, `Stacks.Chow.ord_eq_sub_ringOrd`, `Stacks.Chow.orderOfVanishingMeromorphic_eq_ringOrd`, `Stacks.Chow.orderOfVanishingMeromorphic_eq_sub_ringOrd`.
- 1 command that is not a declaration is left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
