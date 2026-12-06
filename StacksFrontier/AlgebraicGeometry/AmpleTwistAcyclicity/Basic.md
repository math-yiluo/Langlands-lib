# Uniform higher direct image vanishing for ample twists

Module `StacksFrontier.AlgebraicGeometry.AmpleTwistAcyclicity.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `f : X ⟶ S` be proper with `S` Noetherian, `F` a coherent `𝒪_X`-module and `L` an invertible `𝒪_X`-module ample relative to `f`. `exists_isZero_rightDerivedPlus_pushforward_tensorPowModule` (Tag 02O1) gives one `n₀` with `R^p f_*(F ⊗ L^⊗n) = 0` for all `n ≥ n₀` and all `p > 0`. It is the library's relative theorem with its hypothesis `VanishingOverAffineBase` supplied by `vanishingOverAffineBase`, which in turn follows from `twistAcyclicityOverAffineBase`.

`twistAcyclicityOverAffineBase` proves `TwistAcyclicityOverAffineBase`: for `g : T ⟶ W` proper with `W` affine and locally Noetherian and `M` ample invertible on `T`, some `m₀` makes `Hᵖ(T, M^⊗m) = 0` for all `p > 0` and `m ≥ m₀`. First, `exists_isZero_hgroup_tensorPowModule_of_lt` gives a degree `e` with `Hᵖ(T, M^⊗k) = 0` for all `p > e` and all `k : ℤ`, from the bound on higher direct images (Tag 01XJ). Next, a closed immersion `i : T ⟶ ℙⁿ_W` with `M^⊗d ≅ i^*𝒪(1)`, `d ≥ 1`, is used; writing `m = j + d q` with `0 ≤ j < d`, `tensorPowModuleSplitIso` gives `M^⊗(j + d q) ≅ M^⊗j ⊗ i^*(𝒪(1)^⊗q)`. `isZero_Hgroup_tensorModules_pullback` (cohomology along the affine morphism `i` and the projection formula) moves the vanishing to `i_*(M^⊗j) ⊗ 𝒪(1)^⊗q` on `ℙⁿ_W`, where `exists_isZero_hgroup_tensorPowModule_residue` gets a bound from the dévissage and vanishing on projective space. The final bound is `d` times the maximum of the finitely many bounds for `j < d` and `0 < p ≤ e`, plus `d`.

The module docstring also announces the absolute vanishing statement and the projectivity statement of Tag 0B5V; neither is in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [02O1](https://stacks.math.columbia.edu/tag/02O1) | `exists_isZero_rightDerivedPlus_pushforward_tensorPowModule` |  |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | III 2.4.1 | `twistAcyclicityOverAffineBase` | (ii), special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/AmpleTwistAcyclicity/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 9 declarations of the source file 7 are kept. The 2 left out are not needed by the results for which the extract is made: `Stacks.AlgebraicGeometry.AmpleTwistAcyclicity.absoluteVanishingOverAffineBase`, `Stacks.AlgebraicGeometry.AmpleTwistAcyclicity.isProjectiveMorphism_of_isAmple`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
