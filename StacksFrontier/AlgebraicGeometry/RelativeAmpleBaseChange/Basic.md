# Base change of relative ampleness

Module `StacksFrontier.AlgebraicGeometry.RelativeAmpleBaseChange.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `f : X → S`, `g : S′ → S`, `f′ : X ×_S S′ → S′`, and let L be an invertible module on X. The theorem `isRelativelyAmple_modulePullback_unconditional` says that if L is f-ample then its pullback is f′-ample, with no restriction on g. The variant `isRelativelyAmple_modulePullback` takes the locality of relative ampleness on the base as an explicit input.

For opens `U ⊆ S` and `W′ ⊆ g⁻¹U`, `chartIso` identifies `f⁻¹(U) ×_U W′` with `(f′)⁻¹W′`, and `chartModuleIso` identifies the corresponding pullbacks of L. If both opens are affine, the chart projection to `f⁻¹U` is affine, so ampleness on `f⁻¹U` passes to `(f′)⁻¹W′` by `isAmple_modulePullback_preimage_snd`. Such charts cover S′; quasi-compactness of f′ follows by base change, and locality then gives the result.

The module docstring also announces the special cases where S is affine or every affine open of S′ lies over an affine open of S; these are not in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0893](https://stacks.math.columbia.edu/tag/0893) | `isRelativelyAmple_modulePullback_unconditional` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/RelativeAmpleBaseChange/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 20 declarations of the source file 17 are kept. The 3 left out are not needed by the results for which the extract is made: `Stacks.RelativeAmpleBaseChange.chartMap_comp_snd`, `Stacks.RelativeAmpleBaseChange.isRelativelyAmple_modulePullback_of_forall_exists_affine`, `Stacks.RelativeAmpleBaseChange.isRelativelyAmple_modulePullback_of_isAffine`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
