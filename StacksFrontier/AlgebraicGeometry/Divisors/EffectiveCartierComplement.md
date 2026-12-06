# The complement of an effective Cartier divisor is scheme-theoretically dense

Module `StacksFrontier.AlgebraicGeometry.Divisors.EffectiveCartierComplement`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `D ⊂ X` be an effective Cartier divisor on a scheme `X`, given by Mathlib's ideal-sheaf data `I`. The file proves that the open complement `X ∖ D` is scheme-theoretically dense in `X`, and that an effective Cartier divisor is locally principal.

## Results

- `isSchemeTheoreticallyDense_compl_of_isEffectiveCartierDivisor`: if `IsEffectiveCartierDivisor I`, the open `I.support.compl` is scheme-theoretically dense.
- `isLocallyPrincipal_of_isEffectiveCartierDivisor`: an effective Cartier divisor is locally principal.
- `exists_affineOpen_basicOpen_eq_inf_compl_support`: for an effective Cartier divisor, every point of every open `V` has an affine open neighbourhood `W ⊆ V` and a nonzerodivisor `f ∈ Γ(X, W)` with `D(f) = W ∖ D`.
- `basicOpen_eq_inf_compl_support_of_ideal_eq_span`: if `I(W) = (f)` on an affine open `W`, then `D(f) = W ∖ D`.
- `isRegular_res_of_eq_basicOpen`: a nonzerodivisor of `Γ(X, U)`, `U` affine, stays one on a basic open of `U`.
- `injective_app_compl_support`: for every open `V`, restriction `Γ(X, V) → Γ(X ∖ D, V ∖ D)` is injective; `mono_c_of_forall_app_injective` turns this into a monomorphism of sheaves of rings.

## Proof

Density is reduced, through the library's form of Tag 01RE (`isSchemeTheoreticallyDense_opensRange_iff_mono`), to injectivity of the restriction maps of the open immersion of the complement. Injectivity is local, so it is checked on the affine charts above, obtained from the affine-local description of effective Cartier divisors (Tag 01WS) shrunk to a basic open. On such a chart the restriction is `A → A_f`, injective because every power of the nonzerodivisor `f` is a nonzerodivisor.

## What to watch for

- This is only the density half of Tag 07ZU. According to the file's notes, the other half, that the complement is affine over `X` (through Tag 07ZT), is proved in `LocallyPrincipalComplementAffine.lean`, from `isLocallyPrincipal_of_isEffectiveCartierDivisor`.
- `IsEffectiveCartierDivisor` is the library's own notion, the invertibility of the ideal sheaf.

## References

Tag 07ZU (scheme-theoretic density); Tag 01RE and Tag 01WS for the proof; Tag 07ZT for the other half.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [07ZU](https://stacks.math.columbia.edu/tag/07ZU) | `isSchemeTheoreticallyDense_compl_of_isEffectiveCartierDivisor` | scheme-theoretic density |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Divisors/EffectiveCartierComplement.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
