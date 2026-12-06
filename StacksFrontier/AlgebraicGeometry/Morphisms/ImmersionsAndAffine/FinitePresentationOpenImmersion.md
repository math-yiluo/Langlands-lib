# Finite presentation of an open immersion

Module `StacksFrontier.AlgebraicGeometry.Morphisms.ImmersionsAndAffine.FinitePresentationOpenImmersion`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`finitePresentation_iff_quasiCompact_of_isOpenImmersion`: an open immersion is of finite presentation exactly when it is quasi-compact. Open immersions are locally of finite presentation and quasi-separated, so the only extra condition needed for finite presentation is quasi-compactness. The converse follows from the definition of finite presentation of a morphism.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [01TU](https://stacks.math.columbia.edu/tag/01TU) | `finitePresentation_iff_quasiCompact_of_isOpenImmersion` |  |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | IV 1.6.2 | `finitePresentation_iff_quasiCompact_of_isOpenImmersion` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Morphisms/ImmersionsAndAffine/FinitePresentationOpenImmersion.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
