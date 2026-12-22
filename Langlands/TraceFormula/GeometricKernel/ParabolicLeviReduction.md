# Radical semisimple conjugacy: from a standard parabolic to its Levi

Module `Langlands.TraceFormula.GeometricKernel.ParabolicLeviReduction`.

Let `F` be a field, `G` a connected reductive affine group scheme over `Spec F`,
`i : T ⟶ G` a maximal split torus, `ν` a generic cocharacter of `T` and
`J ⊆ Δ(i, ν)` a set of simple relative roots. Write `P_J = M_J N_J` for the
standard parabolic subgroup with its standard Levi factor and unipotent radical
(`standardParabolic`, `standardLevi`, `standardUnipotent`), and `P_J(F)`,
`M_J(F)`, `N_J(F)` for their rational points (`standardParabolicPoints`,
`standardLeviPoints`, `standardUnipotentPoints`). Let `θ : G ≅ G` be an
automorphism and write `θ(r)` for `rationalPoints.mapEquiv θ r`.

A quasi-semisimple part of a rational point `d` is a rational point `s` with
`IsSemisimplePart θ d s`: `s` is `θ`-twisted semisimple and `d = u s = s θ(u)`
for some unipotent rational point `u`.

## Main result

`semisimpleConjugacy_of_levi`: assume

- every rational point of `G` has a quasi-semisimple part (`hex`), and
- the Levi case (`hlevi`): for every `m ∈ M_J(F)`, every `n ∈ N_J(F)`, every
  quasi-semisimple part `s` of `m` and every quasi-semisimple part `t` of `m n`,
  there is `r ∈ N_J(F)` with `t = r⁻¹ s θ(r)`.

Then the same conclusion holds for every `d ∈ P_J(F)` in place of `m`: if
`n ∈ N_J(F)`, `s` is a quasi-semisimple part of `d` and `t` one of `d n`, then
`t = r⁻¹ s θ(r)` for some `r ∈ N_J(F)`.

No property of `θ` beyond being an automorphism of `G` is used, nor is
uniqueness of quasi-semisimple parts or any finiteness hypothesis on `F`.

## Proof

By `standardCocharacter` (the statement `StandardCocharacterStatement`) there
is a standard cocharacter `ζ` of `T` for `J`, and for `χ = ζ ≫ i` the three
standard subgroups are the dynamic subgroups of `χ`:
`P_J = P(χ)`, `M_J = Z(χ)`, `N_J = U(χ)`.

Let `m` be the limit of `d ∈ P(χ)(F)` along `χ` (`Dynamic.limit`), that is the
value at `t = 0` of the extended orbit `t ↦ χ(t) d χ(t)⁻¹`. It lies in the
centralizer `Z(χ)(F) = M_J(F)` (`Dynamic.limit_mem_centralizer`, which uses
that `G` is separated, as it is affine). The point `m⁻¹` of `Z(χ)` has the
constant limit `m⁻¹` (`Dynamic.hasLimit_of_mem_centralizer` and
`Dynamic.HasLimit.inv`), so multiplying orbit extensions
(`Dynamic.HasLimit.mul`) shows that `w = m⁻¹ d` has the limit `m⁻¹ m = 1`,
that is `w ∈ U(χ)(F) = N_J(F)` (`Dynamic.mem_unipotent`). This is the
description of `U(χ)` as the kernel of the limit homomorphism
`P(χ) → Z(χ)` (Conrad–Gabber–Prasad, *Pseudo-reductive groups*, Lemma 2.1.5;
`Dynamic.ker_limitHom`), on rational points.

Choose a quasi-semisimple part `s₀` of `m` (by `hex`). Since `d = m w` and
`d n = m (w n)` with `w, w n ∈ N_J(F)`, the Levi case gives `r₀, r₁ ∈ N_J(F)`
with `s = r₀⁻¹ s₀ θ(r₀)` and `t = r₁⁻¹ s₀ θ(r₁)`. Then `r = r₀⁻¹ r₁ ∈ N_J(F)`
satisfies

`r⁻¹ s θ(r) = r₁⁻¹ r₀ (r₀⁻¹ s₀ θ(r₀)) θ(r₀)⁻¹ θ(r₁) = r₁⁻¹ s₀ θ(r₁) = t`,

using that `θ` acts on rational points by a group automorphism.
