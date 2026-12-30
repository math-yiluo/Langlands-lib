# From the rational quasi-semisimple part to the partition by classes

The conjugacy and principal-point lemmas apply over fields in any universe, with the number field hypothesis for adelic points. The partition statement specializes these results to its own field universe.

This module proves `jordanStatement_of_semisimplePart`: `SemisimplePartStatement` implies
`JordanStatement`. The first assertion of `JordanStatement` is the case of a number field.
The other two assertions, the partition of the principal points by the sets of `Classes θ`
and the properties of each set, follow from the uniqueness of the quasi-semisimple part and
its equivariance under twisted conjugation `x ↦ g⁻¹ x θ(g)`.

## Equivariance (any field)

- `IsUnipotentSection.one`: the identity point is unipotent.
- `IsUnipotentSection.conj_matrix`: if `u` is unipotent, so is `g⁻¹ u g`. In every matrix
  representation, `ρ(g⁻¹ u g) - 1` is the conjugate of `ρ(u) - 1` by `ρ(g)`.
- `TwistedSemisimple.conj`: if `TwistedSemisimple θ s`, then
  `TwistedSemisimple θ (g⁻¹ * s * θ(g))`. With `c = G.innerIso g`, the identity
  `c⁻¹ ≫ adjointAt θ (g⁻¹ s θ(g)) = adjointAt θ s ≫ c⁻¹` holds
  (`innerIso_mul_hom`, `innerIso_inv_hom`, `innerIso_hom_comp`). So composing a stable Borel
  pair `(i, j)` with the base change of `c⁻¹` gives a pair stable under the new twisted
  conjugation, with the same restrictions `e`, `d`. It is again a Borel pair by
  `IsBorelSubgroup.comp_iso` and `IsMaximalTorus.comp_iso`.
- `IsSemisimplePart.self`: a quasi-semisimple `s` is its own quasi-semisimple part, with
  `u = 1`.
- `IsSemisimplePart.conj`: if `IsSemisimplePart θ d s`, then
  `IsSemisimplePart θ (g⁻¹ d θ(g)) (g⁻¹ s θ(g))`, with unipotent part `g⁻¹ u g`.

## Principal points (number field)

- `principal_injective`: the principal map `principal F G` is injective for affine `G`
  (`rational_injective`).
- `mem_rationalSubgroup_iff_principal`: the rational subgroup `rationalSubgroup F G` is the
  image of `principal F G`.
- `principal_comp` and `adelicPointsIso_principal`: the principal map is natural along
  homomorphisms; in particular `adelicPointsIso F θ` maps `principal g` to
  `principal θ(g)`.
- `principal_mem_coarseClass_iff`: `principal d ∈ coarseClass θ s` exactly when
  `IsSemisimplePart θ d (g⁻¹ s θ(g))` for some rational `g`.
- `coarseClass_conj`: `coarseClass θ (g⁻¹ s θ(g)) = coarseClass θ s`.

## The proof of `jordanStatement_of_semisimplePart`

Let `F` be a number field, `G` connected reductive and `θ` an automorphism. The first
assertion is `SemisimplePartStatement` for `F`.

- *Partition.* A point of `rationalSubgroup F G` is `principal d`. Let `s` be the unique
  quasi-semisimple part of `d`. Then `principal d` lies in `coarseClass θ s`, which belongs
  to `Classes θ`. If `principal d` lies in another member `coarseClass θ t`, then
  `IsSemisimplePart θ d (g⁻¹ t θ(g))` for some `g`. Uniqueness gives `s = g⁻¹ t θ(g)`, so the
  two members agree by `coarseClass_conj`.
- *Each member.* Let `coarseClass θ s` be a member, with `TwistedSemisimple θ s`. It contains
  `principal s` by `IsSemisimplePart.self`, and every element is principal by definition.
  For principal `g = principal g₀` and `d = principal d₀`, the point
  `g⁻¹ d θ(g)` is `principal (g₀⁻¹ d₀ θ(g₀))` (`adelicPointsIso_principal`). Its membership
  is equivalent to that of `principal d₀` by `IsSemisimplePart.conj` applied with `g₀` and
  with `g₀⁻¹`.
