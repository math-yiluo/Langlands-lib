# Affine-local characterization of effective Cartier divisors

Module `StacksFrontier.AlgebraicGeometry.Divisors.EffectiveCartierAffineLocal`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `I` be a closed subscheme of a scheme `X`, given as Mathlib's `X.IdealSheafData`. The file proves that `I` is an effective Cartier divisor exactly when, around each point of its support, there is an affine open `U = Spec A` on which the subscheme is `Spec (A/(f))` for a nonzerodivisor `f ∈ A`.

## Definitions

`kernelIdealSheaf I` is the ideal sheaf presented sectionwise, `V ↦ ker(𝒪_X(V) → 𝒪_Z(i⁻¹V))`, as a sheaf of `𝒪_X`-modules; `kernelIdealSheafIso I` identifies it with the categorical kernel `Stacks.ClosedImmersion.idealSheaf` on which `IsEffectiveCartierDivisor` is defined. Helpers (`kernelSection`, `mkKernelSection` and their lemmas) pass between its sections and sections of `𝒪_X`.

## Results

- `isEffectiveCartierDivisor_iff_affineLocal`: `IsEffectiveCartierDivisor I` holds iff for every `x` in `I.supportSet` there are an affine open `U ∋ x`, a nonzerodivisor `f ∈ Γ(X, U)`, and an isomorphism of the pullback of the subscheme to `U` with `Spec (Γ(X, U)/(f))`, compatible with the maps to `Spec Γ(X, U)`.
- `exists_affineOpen_ideal_eq_span_of_isEffectiveCartierDivisor`: for an effective Cartier divisor, every point of `X` has an affine open neighbourhood `U` with `I(U) = (f)` for a nonzerodivisor `f`; in particular the divisor is locally principal.
- `isEffectiveCartierDivisor_of_forall_exists_affineOpen`: the converse, when such a `U` exists around every point of `X`.
- `ker_app_eq_span_res`: if `I(U) = (f)` with `U` affine and `f` a nonzerodivisor, the kernel of `𝒪_X(V) → 𝒪_Z(i⁻¹V)` is `(f|_V)` for every open `V ≤ U`, affine or not. Along the way, `germ_mem_nonZeroDivisors` and `injective_mul_res` show that the germs and restrictions of `f` remain nonzerodivisors.
- `ideal_eq_quotient_of_chart` and `exists_quotient_chart_of_ideal_span`: a chart `Spec (Γ(X, U)/K)` as above forces `I(U) = K`, and `I(U) = (f)` yields such a chart.
- `exists_basicOpen_ideal_eq_top`: off the support, the ideal is the unit ideal on a basic open.

## Proof

Forward: the ideal sheaf is invertible, hence locally trivial (`Stacks.SheafOfModules.exists_bijective_smul_of_isInvertible`, from another file), and a trivializing section over an affine open is a nonzerodivisor generating `I(U)`. Converse: a nonzerodivisor generator trivializes the ideal sheaf over `U` (`idealSheafOverIsoUnit`, through `ker_app_eq_span_res`), and a sheaf trivial on an open cover is invertible. Injectivity is checked on stalks, which are localizations of `Γ(X, U)`; surjectivity by gluing over basic opens. Points off the support are covered with the generator `1`.

## What to watch for

`IsEffectiveCartierDivisor` is the library's own notion: invertibility of the categorical kernel ideal sheaf. The file passes between the library's two invertibility predicates with `Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry`.

## References

Tag 01WS (the main equivalence), Tag 01WR, Tag 0B8M.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [01WS](https://stacks.math.columbia.edu/tag/01WS) | `isEffectiveCartierDivisor_iff_affineLocal` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Divisors/EffectiveCartierAffineLocal.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 30 declarations of the source file 28 are kept. The 2 left out are not needed by the results for which the extract is made: `Stacks.Divisors.kernelSection_res`, `Stacks.Divisors.kernelSection_smul`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
