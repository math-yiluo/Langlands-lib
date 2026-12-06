# A criterion for the twist comparison along an open immersion

Module `StacksFrontier.AlgebraicGeometry.TwistBaseChange.Iso`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let ψ : 𝒜 →+*ᵍ ℬ be a map of ℕ-graded rings such that the induced morphism `mapHom` from the open U(ψ) ⊆ Proj ℬ to Proj 𝒜 is an open immersion.

- `isIso_twistMap_of_inputs`: if the fibre comparison `twistFibreMap` is injective at every point of U(ψ) and homogeneous fractions lift pointwise (`FractionLift`), then the comparison map `twistMap` on the n-th twisting sheaf is an isomorphism, for every n ∈ ℤ.
- `restrictTwistMap` is the comparison transported from the pullback to the restriction along `mapHom`, obtained by transposing `adjointTwistMap` (the adjoint comparison as a morphism of 𝒪-modules on Proj 𝒜); `restrictTwistMap_app` and `restrictTwistMap_app_val` describe it on sections and pointwise.
- `injective_restrictTwistMap_app` and `mono_restrictTwistMap`: fibrewise injectivity makes it injective on sections, hence a monomorphism; `surjective_imageIndex` supplies the reindexing of points it uses. `epi_restrictTwistMap`: fraction lifting makes it locally surjective, hence an epimorphism. `isIso_restrictTwistMap`: under both hypotheses it is an isomorphism.
- `leftAdjointUniq_hom_app_homEquiv_symm`: for two left adjoints of one right adjoint, the canonical isomorphism between them carries the inverse transpose in one adjunction to the inverse transpose in the other.

Restriction and pullback along `mapHom` are both left adjoint to pushforward, so by the last lemma invertibility of `restrictTwistMap` gives invertibility of `twistMap`. The fibre and fraction hypotheses are not discharged here. The module docstring also announces the isomorphism for a localization away from a degree-zero element and for restriction along a basic open inclusion; these are not in the file.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | II 8.12.4 | `adjointTwistMap` | special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/TwistBaseChange/Iso.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 16 declarations of the source file 12 are kept. The 4 left out are not needed by the results for which the extract is made: `Stacks.AlgebraicGeometry.TwistBaseChange.isIso_projMapData_twistMap`, `Stacks.AlgebraicGeometry.TwistBaseChange.isIso_projMapData_twistMap_res`, `Stacks.AlgebraicGeometry.TwistBaseChange.isIso_twistMap`, `Stacks.AlgebraicGeometry.TwistBaseChange.isIso_twistMap_res`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
