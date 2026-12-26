# Geometric points, characters and normalizers for the Weyl comparison

Module `Langlands.Stabilization.TwistedElliptic.EndoscopicWeylPoints`, namespace
`Langlands.Stabilization.TwistedElliptic.WeylPoints`.

General facts about split tori, their automorphisms and normalizing points. They are used by
the modules proving `EndoscopicWeylStatement`.

## Split tori over a field `k`

- `hom_ext_of_isSplitTorus`: homomorphisms into a split torus are determined by their
  composites with all characters. After a splitting of the torus, every homomorphism `m` into
  it is the sum over the coordinates `i` of `(m ≫ χ_i) ≫ λ_i`, where `χ_i` and `λ_i` are the
  coordinate characters and cocharacters (`splitTorus.sum_proj_comp_single`).
- `one_sub_comp_comp`: for a root datum whose pairing is the character pairing,
  precomposing a character with `1 - α ≫ α^∨` gives its reflection.
- `hom_eq_of_characterAut_eq_reflection`: an automorphism of a split torus that acts on
  characters as the reflection of a root is `1 - α ≫ α^∨`.
- `characterAut_injective`, `characterAut_refl`, `characterAut_trans`,
  `characterAut_reflectionIso`: the action `σ ↦ (χ ↦ σ⁻¹ ≫ χ)` of automorphisms on
  characters is injective, sends the identity to `1`, reverses composition, and sends
  `latticeReflectionIso` to the reflection of the root datum.

## Geometric points (fields `F`)

- `atGeom_comp'`, `onPoints_eq_atGeom`, `geomIso_eq_atGeom`: relations between the three
  descriptions of the action of a homomorphism on geometric points.
- `conj_onPoints_of_isNormalizingPoint`: if `n` normalizes the base change of `i` through
  `σ`, then conjugation by `n` maps `i(a)` to `i(σ(a))` on geometric points. This is
  `InnerFormTransport.geomIso_innerIso` combined with the defining identity of
  `IsNormalizingPoint`.
- `mem_range_carrier_iff`: a rational point of the base change lies in the range of the
  base-changed torus exactly when the corresponding geometric point lies in the image of
  `onPoints i`.
- `mem_normalizerPoints_of_normalizes`: a geometric point whose conjugation preserves the
  geometric points of a closed torus, split over the algebraic closure, normalizes the
  base-changed torus. The geometric torus is smooth, hence reduced
  (`SmoothReducedProof.isReduced_of_smooth_over_field`), so the normalizer can be tested on
  points over the algebraic closure
  (`SubgroupFunctor.normalizer_range_carrier_base_eq_algClosed_points`).
- `torusMulAut τ`: an automorphism `τ` of `geometric S` as an automorphism of
  `Geom S.toGrp`, with `torusMulAut_apply`, `torusMulAut_refl`, `torusMulAut_trans` and
  `torusMulAut_reflectionIso` (it sends `latticeReflectionIso` to `GeometricRoot.reflection`).
- `exists_iso_of_mem_weylGroup`: let `P` be a root datum of the split geometric torus whose
  pairing is the character pairing, and `W` a subgroup containing the reflections of the
  roots of `P`. For every element `w` of the Weyl group of `P` there is an automorphism `τ`
  of the torus with `characterAut τ = w` on characters and `torusMulAut τ ∈ W`. The proof is
  by induction over the generation of the Weyl group by reflections
  (`RootPairing.weylGroup.induction`). A reflection is realized by `latticeReflectionIso`,
  via `characterAut_reflectionIso`, and products by composition, via `characterAut_trans`
  and `torusMulAut_trans`.
