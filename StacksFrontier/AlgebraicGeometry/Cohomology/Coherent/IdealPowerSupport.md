# Annihilation by an ideal power from affine supports

Module `StacksFrontier.AlgebraicGeometry.Cohomology.Coherent.IdealPowerSupport`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

On a Noetherian scheme `X`, let `F` be a coherent `𝒪_X`-module (root `SheafOfModules.IsCoherent`) and `I : X.IdealSheafData`. The theorem `exists_idealPowerMultiple_eq_bot_iff_supp_subset` states that `idealPowerMultiple I n F = ⊥` for some `n` if and only if `SheafOfModules.supp F ⊆ I.support`. It is proved on affine opens, where the ring of sections is Noetherian, the module of sections is finite, and Tag 00L6 (`main_theorem_00l6`) says that a power of an ideal kills a finite module exactly when the module's support lies in the zero locus of the ideal. The lemma `idealPowerMultiple_eq_bot_iff` reduces the vanishing of `I ^ n F` to the vanishing of `I(U) ^ n • Γ(F, U)` on every affine open `U`.

The forward direction uses an affine neighbourhood of each point of the support and `mem_support_of_ideal_le_primeIdealOf`. For the reverse direction, `support_sections_subset_zeroLocus` and Tag 00L6 give an exponent on each affine open; quasi-compactness gives a finite affine cover, whose largest exponent works on each member (`smul_pow_eq_bot_of_le_exponent`). The lemma `smul_pow_eq_bot_of_le`, built on `smul_restrict_eq_zero`, carries the vanishing to smaller affine opens. Inside any affine open one then covers by affine opens on which the product vanishes and concludes by sheaf separation.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [01Y9](https://stacks.math.columbia.edu/tag/01Y9) | `exists_idealPowerMultiple_eq_bot_iff_supp_subset` |  |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | I 9.3.4 | `exists_idealPowerMultiple_eq_bot_iff_supp_subset` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Cohomology/Coherent/IdealPowerSupport.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
