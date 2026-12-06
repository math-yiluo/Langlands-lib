# Open immersions from pullbacks of rings

Module `StacksFrontier.AlgebraicGeometry.NoetherianApproximation.FibreProductOpenImmersion`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

A cartesian square of commutative rings gives an open immersion on a union of principal opens when the opposite side becomes an isomorphism after the corresponding localizations.

`AlgebraicGeometry.isOpenImmersion_iSup_basicOpen_comp_SpecMap_of_isPullback` assumes that `B′` is the corner of a pullback square for maps `s : B → R` and `t : R′ → R`. Given finite families `fᵢ ∈ R′` and `gᵢ ∈ B` with `t(fᵢ) = s(gᵢ)`, require the induced localization map `B[gᵢ⁻¹] → R[s(gᵢ)⁻¹]` to be bijective for each `i`. The union of the `D(fᵢ)` in `Spec R′` then maps by an open immersion to `Spec B′`.

The pullback lifts each compatible pair to an element of `B′`. Localizing at the lift preserves the cartesian square, so the bijectivity hypothesis gives an isomorphism on the corresponding principal opens. Target locality combines these to prove the claim.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [01Z9](https://stacks.math.columbia.edu/tag/01Z9) | `isOpenImmersion_iSup_basicOpen_comp_SpecMap_of_isPullback` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/NoetherianApproximation/FibreProductOpenImmersion.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
