# The rational quasi-semisimple part in the adjoint group

The proof works over a field in any universe. The finite outer order argument uses descent in that same universe.

This module collects the steps of the existence of the rational quasi-semisimple part that
take place in an adjoint group, and the two results that pass from the adjoint group back to
a connected reductive group through a central quotient. The final argument is
`semisimplePart` in `Langlands.TraceFormula.GeometricKernel.JordanProof`.

Notation: `F` is a field (of characteristic zero where stated), `K = AlgebraicClosure F`,
`Int x = A.innerIso x` is conjugation `y ↦ x y x⁻¹`, and `α ^ m` stands for the `m`-fold
composite `(fun e => e ≪≫ α)^[m] (Iso.refl _)` of an automorphism `α`.

## Automorphisms and rational points

- `iterate_trans_comm`: an automorphism commutes with its own iterates.
- `rationalPoints_map_comp`: on rational points, `f ≫ g` acts as `g ∘ f`.
- `map_iterate_eq_self`: a rational point fixed by `α` is fixed by every `α ^ m`.
- `mem_center_of_innerIso_hom_eq_id`: if `Int w` is the identity, then `w` is central
  (`comp_innerIso_hom`, `PinnedAutomorphismGroup.comp_eq_constantPoint`).
- `eq_of_innerIso_hom_eq_of_isAdjoint`: in an adjoint group (`IsAdjoint`, trivial centre),
  `Int w = Int w'` implies `w = w'`.
- `map_eq_self_of_iterate_eq_innerIso`: in an adjoint group, if `α ^ m = Int x`, then
  `α(x) = x`. Indeed `Int(α x) ≫ α = α ≫ Int x` (`innerIso_hom_comp`) while `Int x` commutes
  with `α`, so `Int(α x) = Int x`.
- `iterate_trans_innerIso`: if `α(w) = w`, then `(α ≪≫ Int w) ^ m = α ^ m ≪≫ Int(w ^ m)`.
- `iterate_trans_innerIso_inv`: if `α ^ m = Int x` and `α(v) = v`, then
  `(α ≪≫ Int v⁻¹) ^ m = Int((v ^ m)⁻¹ x)`.
- `IsUnipotentSection.pow'`: powers of unipotent rational points are unipotent
  (`isNilpotent_pow_sub_one`).

## Jordan decomposition over `F` (characteristic zero)

- `rationalExtend_injective_of_isConnectedReductive`: `G(F) → G(K)` is injective for `G`
  connected reductive (`GaloisPoint.extend_injective`).
- `jordan_unique_rational`: uniqueness of the rational Jordan decomposition with the
  semisimple part tested over `K`: if `s u = s' u'` with `s`, `s'` semisimple over `K`, `u`,
  `u'` unipotent, `s` commuting with `u` and `s'` with `u'`, then `s = s'` and `u = u'`. Map
  to `G(K)` (`isUnipotentSection_rationalExtend`), apply `semisimple_unipotent_unique` there
  and use injectivity.
- `jordan_parts_map_eq`: an automorphism `α` fixing `x = s u` fixes `s` and `u`, since
  `α(s) α(u)` is another Jordan decomposition of `x`
  (`GaloisPointComparison.rationalExtend_map`, `IsSemisimpleSection.map`).

## The unipotent twist in the adjoint group

`exists_adjoint_unipotent`: let `A` be connected reductive and adjoint over `F` of
characteristic zero, and `α` an automorphism of `A`. There are `m > 0` and rational points
`x`, `v` with

- `α ^ m = Int x`;
- `v` unipotent, `α(v) = v` and `v x = x v`;
- `(v ^ m)⁻¹ x` semisimple over `K`;
- uniqueness: every unipotent `v'` commuting with `x` such that `(v' ^ m)⁻¹ x` is semisimple
  over `K` equals `v`.

Proof. `IsAdjoint.exists_iterate_eq_innerIso` gives `m > 0` and `x` with `α ^ m = Int x`, and
`map_eq_self_of_iterate_eq_innerIso` gives `α(x) = x`. Write `x = x_s v₀` by
`exists_rational_jordan`; `α` fixes `x_s` and `v₀` (`jordan_parts_map_eq`). Let `v` be the
unique unipotent `m`-th root of `v₀` (`existsUnique_unipotent_root`). Then `α(v)` and
`x_s v x_s⁻¹` are unipotent `m`-th roots of `α(v₀) = v₀` and of `x_s v₀ x_s⁻¹ = v₀`, so both
equal `v`. Thus `v` commutes with `x_s` and with `v₀ = v ^ m`, hence with `x`, and
`(v ^ m)⁻¹ x = x_s` is semisimple. For uniqueness, `v'` commutes with `x`, so
`((v' ^ m)⁻¹ x) (v' ^ m)` and `x_s v₀` are two Jordan decompositions of `x`
(`IsUnipotentSection.pow'`); `jordan_unique_rational` gives `v' ^ m = v₀`, and the uniqueness
of roots gives `v' = v`.

## Stable Borel pairs

- `baseChange_iterate_eq_innerIso`: an identity `τ ^ m = Int t` survives base change to `K`,
  with `t` replaced by its image `rationalExtend F K A t` (`mapIso_iterate_trans`,
  `baseChange_innerIso_hom`, `rationalExtend_eq_baseChangeBasePoint`).
- `exists_stableBorelPair_adjoint`: with the data of `exists_adjoint_unipotent`, the
  automorphism `τ = α ≪≫ Int v⁻¹` preserves a Borel pair of the base change of `A` to `K`.
  Here `τ ^ m = Int t` with `t = (v ^ m)⁻¹ x` (`iterate_trans_innerIso_inv`), `t` is
  semisimple over `K`, and `τ(t) = t` because `α` fixes `v` and `x` and `v` commutes with
  `t`. `twistedStableBorelPair` applies over `K`.
- `twistedSemisimple_of_comp_eq`: let `π : G ⟶ A` be a flat surjection locally of finite
  presentation with central kernel between connected reductive groups, `s` a rational point
  of `G` and `τ` an automorphism of `A` with `adjointAt θ s ≫ π = π ≫ τ`. If the base change
  of `τ` to `K` preserves a Borel pair, then `TwistedSemisimple θ s`. The base change of `π`
  keeps its properties (`MorphismProperty.overPullbackMap`, `IsCentral.baseChange`,
  `kernelBaseChangeIso`), and `exists_stableBorelPair_lift` lifts the pair.
- `adjointAt_inv_mul_comp`: for an adjoint quotient `π : G ⟶ A` (`IsAdjointQuotient`),
  `adjointAt θ (u⁻¹ d) ≫ π = π ≫ (σ_A ≪≫ Int(π u)⁻¹)`, where `σ_A = hπ.mapIso hπ (adjointAt θ d)`
  is the automorphism of `A` induced by `adjointAt θ d`. This follows from
  `adjointAt θ (u⁻¹ d) = adjointAt θ d ≪≫ Int u⁻¹` (`innerIso_mul_hom`),
  `Int u⁻¹ ≫ π = π ≫ Int(π u⁻¹)` (`innerIso_hom_comp`) and
  `π ≫ σ_A = adjointAt θ d ≫ π` (`IsAdjointQuotient.comp_mapIso_hom`).
