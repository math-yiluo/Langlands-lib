# A zero scheme is effective Cartier exactly for a regular section

Module `StacksFrontier.AlgebraicGeometry.Divisors.ZeroSchemeRegular`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a global section s of an invertible module L on a scheme X, `isEffectiveCartierDivisor_zeroScheme_iff_isRegularSection` (Tag 02OR (4)) shows that the zero scheme Z(s) is an effective Cartier divisor if and only if s is regular in the library's sense (`StacksIsRegularSection`: multiplication by s, 𝒪_X → L, is a monomorphism).

For any module, `Scheme.Modules.unitHomEquiv_symm_app_apply` reads the morphism `𝒪_X → L` of a global section as multiplication by its restriction. If the section is regular, this map is monic, giving injectivity on sections over every open (`injective_unitHomEquiv_symm_app_of_isRegularSection`). On an affine U with a supplied linear trivialization of sections, `isRegular_coordinate_of_isRegularSection` gives a nonzerodivisor coordinate; this implication does not need global invertibility.

For invertible L, `exists_affineOpens_linearEquiv_le` supplies such affine neighbourhoods inside any open. If `Z(s)` is effective Cartier, `isRegular_germ_of_isEffectiveCartierDivisor` shows that the germ of the coordinate is regular: on a common affine refinement it divides another generator of the same ideal whose germ is regular. Cancelling those germs gives `eq_of_smul_restrict_eq_of_isEffectiveCartierDivisor` on each open. The main theorem obtains regularity from this sectionwise injectivity, and the Cartier property from local principal generation by the regular coordinates of `isRegular_coordinate_of_isRegularSection`. No integrality hypothesis on X is used.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [02OR](https://stacks.math.columbia.edu/tag/02OR) | `isEffectiveCartierDivisor_zeroScheme_iff_isRegularSection` | cartier_iff_regular |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Divisors/ZeroSchemeRegular.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
