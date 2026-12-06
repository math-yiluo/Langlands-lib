# Derived dual of a residue field

Module `StacksFrontier.RingTheory.Dualizing.ResidueFieldShift`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `A` be a Noetherian ring, `K` a dualizing complex over `A` (`IsDualizingComplex K`, in the derived category of `ModuleCat.{max v u} A`), `m` a maximal ideal and `κ = A/m`. Write `RHom_A(κ, K)` for `(derivedHom (Ideal.Quotient.mk m)).obj K` in `D(κ)`.

- `Dualizing.simple_of_isDualizingComplex_field`: a dualizing complex `M` over a field `k` is a simple object of `D(k)`.
- `Dualizing.derivedHom_residueField_iso_shift` (Tag 0A7L): `RHom_A(κ, K) ≅ κ⟦n⟧` for some `n : ℤ`, with `κ` (lifted to the module universe) placed in degree zero.
- `Dualizing.derivedHom_localResidueField_iso_shift`: the same for a Noetherian local ring and `IsLocalRing.residue A`, the form used by `Dualizing.IsNormalizedDualizingComplex`.

Proof. For simplicity, take a bounded injective representative `I` of `M`; the homothety condition says that `Dualizing.homothety I` is a quasi-isomorphism, and with `Dualizing.homComplex_represents_derivedHom` this gives a bijection from `k` onto `End(M)` sending `a` to `a • 𝟙`. So every endomorphism is zero or invertible and `𝟙 ≠ 0`, and `DerivedCategory.Invertible.simple_of_endomorphism_eq_zero_or_isIso` applies. For Tag 0A7L, `RHom_A(κ, K)` is dualizing over `κ` because `A → κ` is finite (`Dualizing.isDualizingComplex_derivedHom_of_finite`, Tag 0AX0), hence simple and cohomologically bounded, and `Dualizing.simple_bounded_iso_shift_field` finishes.

The field structure on `A ⧸ m` is built over the quotient's existing ring structure, so that `D(κ)` is formed from it.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0A7L](https://stacks.math.columbia.edu/tag/0A7L) | `derivedHom_residueField_iso_shift` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Dualizing/ResidueFieldShift.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
