# Associated sheaves under affine pullback and pushforward

Module `StacksFrontier.AlgebraicGeometry.Scheme.QuasiCoherent.AffineTilde`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `φ : R ⟶ S` be a homomorphism of commutative rings and `Spec.map φ : Spec S ⟶ Spec R` the induced morphism. `AlgebraicGeometry.pushforwardΓLinearEquiv` identifies the global sections of the pushforward of a sheaf of modules `N` on `Spec S` with the global sections of `N`, scalars restricted along `φ`; the underlying map is the identity, and linearity is the naturality of `Scheme.ΓSpecIso`. These assemble into the natural isomorphism `pushforwardΓIso`.

`pullbackTildeIso` identifies the pullback of the sheaf associated to an `R`-module `M` with the sheaf associated to its extension of scalars `S ⊗[R] M`, naturally in `M`: both functors are left adjoints, and `pushforwardΓIso` identifies their right adjoints. `pullbackTildeIso_hom_app_unit_toOpen` normalizes it on global sections: after the unit of the pullback–pushforward adjunction, the section represented by `m` goes to the section represented by `1 ⊗ m`.

For an `S`-module `N`, `pushforwardTildeΓIso` identifies `N` with scalars restricted along `φ` with the global sections of the pushforward of its associated sheaf, naturally in `N`. Applying `tilde` to it and then the tilde–global-sections counit over `R` gives the comparison `pushforwardTildeNatTrans` from the sheaf associated to the restriction of scalars to the pushforward of the associated sheaf. It is an isomorphism (`isIso_pushforwardTildeNatTrans_app`, `isIso_pushforwardTildeNatTrans`) because the counit is invertible on such a pushforward (Mathlib's `isIso_fromTildeΓ_pushforward`), and `pushforwardTildeIso` is its inverse.

The module docstring also announces normalizations of the pushforward isomorphism on global sections; these are not in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [01I9](https://stacks.math.columbia.edu/tag/01I9) | `pullbackTildeIso` | affine_pullback_tilde |
| [01I9](https://stacks.math.columbia.edu/tag/01I9) | `pullbackTildeIso_hom_app_unit_toOpen` | affine_pullback_tilde |
| [01I9](https://stacks.math.columbia.edu/tag/01I9) | `pushforwardTildeIso` | affine_pushforward_tilde |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Scheme/QuasiCoherent/AffineTilde.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 11 declarations of the source file 9 are kept. The 2 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.pushforwardTildeIso_hom_app_toOpen`, `AlgebraicGeometry.pushforwardTildeNatTrans_app_toOpen`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
