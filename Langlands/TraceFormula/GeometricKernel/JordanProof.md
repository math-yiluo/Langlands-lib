# Proof of the rational twisted Jordan decomposition

`existsUnique_semisimplePart` gives existence and uniqueness in any field universe under the characteristic zero hypothesis. `semisimplePart` specializes it to `SemisimplePartStatement`.

This module proves `jordan : JordanStatement` (`Langlands.TraceFormula.GeometricKernel.Jordan`)
as `jordanStatement_of_semisimplePart semisimplePart`. Here `semisimplePart` proves
`SemisimplePartStatement`: over a field `F` of characteristic zero, for `G` connected
reductive, an automorphism `θ` and a rational point `d`, there is exactly one rational `s`
with `IsSemisimplePart θ d s`, that is, `TwistedSemisimple θ s` and `d = u s = s θ(u)` for a
unipotent rational `u`. `jordanStatement_of_semisimplePart`
(`Langlands.TraceFormula.GeometricKernel.JordanReduction`) derives the partition and class
assertions of `JordanStatement` from it. No condition on the order of `θ`, on the centre or
elsewhere, is used.

## Source and route

The statement is the rational Jordan decomposition in a twisted space of Labesse–Waldspurger,
*La formule des traces tordue*, `labesse-waldspurger-2012-friday-morning-seminar`, file
`1204.2888.tex`, lines 4445–4474. The proof here goes through the adjoint quotient
`π : G ⟶ A`. On `A` the twisting automorphism has finite order modulo inner automorphisms
(`IsAdjoint.exists_iterate_eq_innerIso`), which reduces quasi-semisimplicity to the ordinary Jordan
decomposition of one rational point of `A`. The centre of `G`, on which `θ` may act with
infinite order, is the kernel of `π` and plays no role.

## Lemmas

- `rationalPoints_map_adjointAt_hom`: `adjointAt θ p` acts on rational points by
  `y ↦ p θ(y) p⁻¹`.
- `isSemisimpleSection_of_twistedSemisimple_comp`: let `π : G ⟶ A` be a flat surjection
  locally of finite presentation with central kernel between connected reductive groups,
  `TwistedSemisimple θ s`, and `τ` an automorphism of `A` with
  `adjointAt θ s ≫ π = π ≫ τ` and `τ ^ m = Int w`. Then `w` is semisimple over
  `K = AlgebraicClosure F`. After base change to `K`, `exists_maximalTorus_of_iterate_eq_innerIso`
  puts the image of `w` in a maximal torus of `A`, and `isSemisimpleSection_of_isMaximalTorus`
  applies.

## The proof of `semisimplePart`

Let `π : G ⟶ A` be an adjoint quotient (`adjointQuotientExistence`): `A` is adjoint and
connected reductive, `π` is flat, surjective, locally of finite presentation, and its kernel
is the centre of `G`, hence central. Let `σ = adjointAt θ d` and `σ_A` the induced automorphism
of `A` (`IsAdjointQuotient.mapIso`), so that `σ ≫ π = π ≫ σ_A`.

`exists_adjoint_unipotent` applied to `σ_A` gives `m > 0`, `x`, `v` with `σ_A ^ m = Int x`,
`v` unipotent, `σ_A(v) = v`, `v x = x v`, `(v ^ m)⁻¹ x` semisimple over `K`, and the
uniqueness of such `v`. `existsUnique_unipotent_lift` gives the unique unipotent `u` in `G(F)`
with `π(u) = v`.

*Existence.* `σ(u)` is unipotent with `π(σ u) = σ_A(π u) = v`, so `σ(u) = u` by uniqueness of
the lift, that is `d θ(u) = u d` (`rationalPoints_map_adjointAt_hom`). Put `s = u⁻¹ d`. Then
`d = u s`, and `s θ(u) = u⁻¹ d θ(u) = d`. By `adjointAt_inv_mul_comp`, `adjointAt θ s` lies
over `σ_A ≪≫ Int v⁻¹`, which preserves a Borel pair over `K`
(`exists_stableBorelPair_adjoint`); `twistedSemisimple_of_comp_eq` gives
`TwistedSemisimple θ s`.

*Uniqueness.* Let `IsSemisimplePart θ d s'` with unipotent part `u'`: `d = u' s'` and
`d = s' θ(u')`. Then `d θ(u') = u' s' θ(u') = u' d`, so `σ(u') = u'` and `s' = u'⁻¹ d`. Put
`v' = π(u')`, a unipotent point with `σ_A(v') = v'`. It commutes with `x`, because
`Int x = σ_A ^ m` fixes it (`map_iterate_eq_self`). By `adjointAt_inv_mul_comp`,
`adjointAt θ s'` lies over `τ' = σ_A ≪≫ Int v'⁻¹`, and `τ' ^ m = Int((v' ^ m)⁻¹ x)`
(`iterate_trans_innerIso_inv`). `isSemisimpleSection_of_twistedSemisimple_comp` makes
`(v' ^ m)⁻¹ x` semisimple over `K`. The uniqueness clause of `exists_adjoint_unipotent` gives
`v' = v`, uniqueness of unipotent lifts gives `u' = u`, and so `s' = u⁻¹ d = s`.
