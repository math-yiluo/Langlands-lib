# Composition of relative ampleness over a quasi-compact base

Module `StacksFrontier.AlgebraicGeometry.AmplePullbackDatum.Composition`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For an invertible module `L` ample relative to `f : X ⟶ Y` and an open `V ⊆ Y`, the restriction of `L` to `f⁻¹V` is ample relative to `f ∣_ V` (`Stacks.AmplePullbackDatum.isRelativelyAmple_morphismRestrict`). The proof is base change of relative ampleness (Tag 0893, from another file) along the open immersion of `V`.

Let `f : X ⟶ Y` and `g : Y ⟶ S`, with `L` and `M` invertible and ample relative to `f` and `g` respectively. For an affine open `U ⊆ S`, the restriction of `M` to `g⁻¹U` is ample, and the restriction of `L` to `f⁻¹(g⁻¹U)` is ample relative to the restricted `f`. Applying `eventualAffineDatum` to these restricted data yields `Stacks.AmplePullbackDatum.relativeEventualAffineDatum`. The open `g⁻¹U` itself need not be affine. If `S` is quasi-compact, the composition criterion of another file then supplies one threshold `n` such that `L ⊗ f^*(M^⊗a)` is ample relative to `g ∘ f` for every `a ≥ n` (`exists_threshold_isRelativelyAmple_comp`, Tag 0C4K).

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0C4K](https://stacks.math.columbia.edu/tag/0C4K) | `exists_threshold_isRelativelyAmple_comp` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/AmplePullbackDatum/Composition.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
