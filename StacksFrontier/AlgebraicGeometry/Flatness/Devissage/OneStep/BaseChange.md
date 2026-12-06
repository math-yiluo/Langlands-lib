# Affine base change of one-step dévissage

Module `StacksFrontier.AlgebraicGeometry.Flatness.Devissage.OneStep.BaseChange`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a one-step dévissage over s in S and a morphism h : S' → S with S' affine and h(s') = s, `OneStepDevissage.baseChange` constructs `BaseChangeData` for the pulled-back module and structural morphism. The data includes the base-changed closed and smooth schemes, the pullback squares for the maps, the module identification, and a one-step dévissage over s'. The finite, smooth and closed-immersion conditions are preserved by base change; the module is identified using affine pushforward base change.

The theorem `topologicalKrullDim_fiber_eq_of_isPullback` preserves fibre dimension under base change for a locally finite-type morphism. The theorem `topologicalKrullDim_supp_fiber_eq_of_isPullback` gives the support-dimension counterpart for finite-type modules when their supports are related by inverse image. This is Tag 05H7 for unpointed one-step data; tracking a distinguished point requires a separate result.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [05H7](https://stacks.math.columbia.edu/tag/05H7) | `baseChange` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Flatness/Devissage/OneStep/BaseChange.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
