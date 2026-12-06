# Gorenstein local rings and residue-field Ext

Module `StacksFrontier.RingTheory.Dualizing.Gorenstein`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

A Noetherian local ring is Gorenstein when its regular module in degree zero is a dualizing complex. The theorem `IsRegularLocalRing.isGorensteinLocalRing` proves that regular local rings satisfy this property: the regular module has finite injective dimension (Ext from every quotient `A ⧸ I` vanishes beyond the global dimension), its cohomology is finite, and its scalar map to derived endomorphisms is a quasi-isomorphism.

The theorem `isGorensteinLocalRing_iff_residueField_ext_vanishing` characterizes Gorensteinness by vanishing of Ext from the residue field to the regular module in all sufficiently high degrees, via the residue-field criterion for finite injective dimension of a bounded-below complex with finite cohomology; for the converse, the homothety on a bounded injective representative is shown to be a quasi-isomorphism by comparing it with the map induced by a quasi-isomorphism from the regular module. Here the residue field is `Shrink (A ⧸ 𝔪)`.

The module docstring also announces a Gorenstein predicate for arbitrary Noetherian rings and the corollary that regular rings are Gorenstein; neither is in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0DW7](https://stacks.math.columbia.edu/tag/0DW7) | `IsGorensteinLocalRing` | (1) |
| [0AWX](https://stacks.math.columbia.edu/tag/0AWX) | `IsRegularLocalRing.isGorensteinLocalRing` | regular local rings |
| [0BJI](https://stacks.math.columbia.edu/tag/0BJI) | `isGorensteinLocalRing_iff_residueField_ext_vanishing` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Dualizing/Gorenstein.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 34 declarations of the source file 31 are kept. The 3 left out are not needed by the results for which the extract is made: `Dualizing.IsGorensteinRing`, `Dualizing.IsRegularRing.isGorensteinRing`, `Dualizing.liftedSourceIso_inv_zero_apply`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
