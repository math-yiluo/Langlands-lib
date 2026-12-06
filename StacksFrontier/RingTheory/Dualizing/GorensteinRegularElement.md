# Gorensteinness modulo a regular element

Module `StacksFrontier.RingTheory.Dualizing.GorensteinRegularElement`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a Noetherian local ring A and a nonzerodivisor f in its maximal ideal, `isGorensteinLocalRing_quotient_span_singleton_iff` proves that A is Gorenstein exactly when A/(f) is. The Ext sequence of multiplication by f shows that `Ext^i_A(A/(f), A)` vanishes for `i ≠ 1` and is `A/(f)` for `i = 1`, so the derived Hom of A/(f) into A, as a complex over A/(f), is A/(f) placed in degree 1. A criterion for quotients with such a derived Hom, which compares the eventual vanishing of residue-field Ext over A and over A/(f), then gives the equivalence.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0BJJ](https://stacks.math.columbia.edu/tag/0BJJ) | `isGorensteinLocalRing_quotient_span_singleton_iff` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Dualizing/GorensteinRegularElement.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
