# Normality of the completion of a finite subalgebra

Module `StacksFrontier.RingTheory.AdicCompletion.Normal`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let A be a Noetherian local ring and B→C an injective map of finite A-algebras in a compatible scalar tower. If B is normal and C completed along the ideal extended from the maximal ideal of A is normal, then the corresponding completion of B is normal. The theorem `isNormalRing_adicCompletion_of_finite_injective` uses Serre's normality conditions and flatness of completion. Normality at the small-codimension localizations is controlled by the finite map and faithful-flat arguments over the height-at-most-one local rings. It does not assert normality of every completion of a normal ring.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0BGH](https://stacks.math.columbia.edu/tag/0BGH) | `isNormalRing_adicCompletion_of_finite_injective` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/AdicCompletion/Normal.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 10 declarations of the source file 9 are kept. The 1 left out are not needed by the results for which the extract is made: `depth_eq_depth_map_of_surjective`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
