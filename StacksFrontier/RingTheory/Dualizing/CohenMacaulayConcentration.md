# Cohomology under shifts and for single-degree objects

Module `StacksFrontier.RingTheory.Dualizing.CohenMacaulayConcentration`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Two lemmas on cohomology in the derived category of modules (in universe `max v u`) over a commutative ring `A`. `isZero_homology_shift`: if `H^{n+i}(K)` is zero, then so is `H^i(K⟦n⟧)`. `isZero_homology_of_iso_single`: if `K` is isomorphic to a module `M` placed in degree `n`, then `H^i(K)` is zero for every `i ≠ n`. Both follow from the compatibility of the cohomology functors with shifts and with single complexes.

The module docstring states that the normalized dualizing complex of a Cohen–Macaulay local ring of dimension `d` has cohomology only in degree `−d`; that theorem is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Dualizing/CohenMacaulayConcentration.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 10 declarations of the source file 2 are kept. The 8 left out are not needed by the results for which the extract is made: `Dualizing.extFromUliftRegular`, `Dualizing.homFromUliftRegular`, `Dualizing.instProjectiveModuleCatOfULift_stacksFrontier`, `Dualizing.isCohenMacaulayLocalRing_iff_ulift`, `Dualizing.isZero_homology_of_ne_neg_dim`, `Dualizing.subsingleton_ext_iff_isZero_homology`, `Dualizing.supportDim_ulift`, `Dualizing.supportDim_ulift_eq_self`.
- 1 command that is not a declaration is left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
