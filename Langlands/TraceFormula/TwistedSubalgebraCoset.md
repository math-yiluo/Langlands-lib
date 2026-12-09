# The integral twisted coset condition for the automorphism `x ↦ σ(x)⁻¹`

The module `Langlands.TraceFormula.TwistedSubalgebraCoset` proves the twisted coset condition
for the automorphism `θ(x) = σ(x)⁻¹` of the unit group `Aˣ` of an algebra with involution `σ`,
starting from the ordinary coset condition at the twisted norm. Let `δ ∈ Aˣ`, let
`N(δ) = δ θ(δ) = δ σ(δ)⁻¹` be its twisted norm, and let `α(x) = δ σ(x) δ⁻¹`. Let `K` be a
subgroup of `Aˣ` preserved by `σ` with `δ ∈ K`. Assume the coset condition at `N(δ)` in `Aˣ`:
every `x ∈ Aˣ` with `x⁻¹ N(δ) x ∈ K` lies in `Z(N(δ)) K`. Assume also the twisted norm
condition: every `u ∈ Z(N(δ)) ∩ K` with `α(u) = u` is `α(w) w` for some `w ∈ Z(N(δ)) ∩ K`.
Then every `x ∈ Aˣ` with `x⁻¹ δ θ(x) ∈ K` is `c k` with `c` in the twisted centralizer
`C_θ(δ) = {c : c⁻¹ δ θ(c) = δ}` and `k ∈ K`.

The general theorem assumes both conditions. For `K = R^×`, the units of an `O`-subalgebra `R`
preserved by `σ` with `δ, δ⁻¹ ∈ R`, the finite-subalgebra theorem still assumes the coset
condition at `N(δ)` in `Aˣ`, and proves the twisted norm condition from explicit finite-ring
hypotheses (`R` finite over a complete noetherian local ring `O` with finite residue field,
`R ∩ Z(N(δ))` commutative, `σ` acting on scalars through a ring automorphism of `O`, and an
element `τ ∈ R ∩ Z(N(δ))` with `τ - α(τ)` invertible in `R`; see
[The twisted norm condition](#the-twisted-norm-condition)).

All coset conditions here are one inclusion, the form of `IsTwistedCosetCondition`, and not an
equality of sets. `A` is any ring with an involution, for instance a product of matrix algebras
whose factors the involution permutes. The untwisted analogue for the unitary group, where
`α = σ` and `N(δ)` is replaced by a unitary element, is
[`UnitarySubalgebraCoset`](UnitarySubalgebraCoset.md).

## Setting

`k` is a commutative ring, `A` a `k`-algebra and `σ : AlgebraInvolution k A` a `k`-linear
involution of `A` reversing products, `σ(xy) = σ(y) σ(x)`. `σ.units` is `σ` on `Aˣ`, and
`σ.inverseUnits` is the group automorphism `θ(x) = σ(x)⁻¹` of `Aˣ`. From
[`UnitaryTwistedNorm`](../Shimura/Unitary/UnitaryTwistedNorm.md):
`σ.twistedNorm δ = δ * σ.inverseUnits δ` is `N(δ)`, `σ.twistLinear δ` is the additive map
`x ↦ δ σ(x) δ⁻¹` of `A`, and `AlgebraInvolution.twistedNorm_twistedConj` says that
`N(x⁻¹ δ θ(x)) = x⁻¹ N(δ) x`. For a group homomorphism `θ : G →* G`,
`twistedCentralizer θ δ` is the set of `c` with `c⁻¹ δ θ(c) = δ`, and
`IsTwistedCosetCondition θ δ K` says that every `x ∈ G` with `x⁻¹ δ θ(x) ∈ K` is `c k` with
`c ∈ twistedCentralizer θ δ` and `k ∈ K`. For `θ = MonoidHom.id G` these are the centralizer
`Z(δ)` and the ordinary coset condition.

## The map `α` on units

- `twistUnits σ δ x` is the unit `δ σ(x) δ⁻¹`; `twistUnits_val` says that its value in `A` is
  `σ.twistLinear δ x`.
- `inverseUnits_eq_inv_units`: `θ(x) = σ(x)⁻¹`.
- `twistUnits_mul`, `twistUnits_inv`: `α(xy) = α(y) α(x)` and `α(x⁻¹) = α(x)⁻¹`.
- `twistUnits_twistUnits`: `α(α(x)) = N(δ) x N(δ)⁻¹`, since
  `α(α(x)) = δ σ(δ)⁻¹ x σ(δ) δ⁻¹`.
- `twistUnits_twistedNorm`: `α(N(δ)) = N(δ)⁻¹`.
- `twistUnits_commute`: `α` maps units commuting with `N(δ)` to units commuting with `N(δ)`
  (apply `α` to `x N(δ) = N(δ) x` and use the two previous lemmas).
- `twistUnits_twistUnits_of_commute`: on units commuting with `N(δ)`, `α` is an involution.
- `inverseUnits_twistedConj_eq`: `x⁻¹ δ θ(x) = (α(x) x)⁻¹ δ`.
- `commute_of_mem_twistedCentralizer_id`, `mem_twistedCentralizer_id_of_commute`: membership in
  `twistedCentralizer (MonoidHom.id G) g` is commuting with `g`.

## The correction step

`isTwistedCosetCondition_inverseUnits_of_units`: let `K` be a subgroup of `Aˣ` with `δ ∈ K`
(`hδ`) and `σ(g) ∈ K` for `g ∈ K` (`hσ`). Assume the coset condition at `N(δ)` for `K` in `Aˣ`
(`hK`) and the twisted norm condition (`hnorm`). Then
`IsTwistedCosetCondition σ.inverseUnits δ K` holds.

Proof: let `y = x⁻¹ δ θ(x) ∈ K`. Then `θ(y) ∈ K`, so `x⁻¹ N(δ) x = N(y) = y θ(y) ∈ K`, and
`hK` gives `x = c k₀` with `c ∈ Z(N(δ))` and `k₀ ∈ K`. Then
`c⁻¹ δ θ(c) = k₀ y θ(k₀)⁻¹ ∈ K`, and by `inverseUnits_twistedConj_eq` the element
`v = α(c) c` satisfies `v⁻¹ = (c⁻¹ δ θ(c)) δ⁻¹ ∈ K`. The element `v` commutes with `N(δ)`
(`twistUnits_commute`) and is `α`-fixed, because `α(v) = α(c) α(α(c)) = α(c) c`
(`twistUnits_twistUnits_of_commute`). By `hnorm`, `v = α(w) w` with `w ∈ Z(N(δ)) ∩ K`. Put
`c' = c w⁻¹`. Then `α(c') c' = α(w)⁻¹ α(c) c w⁻¹ = 1`, so `c'⁻¹ δ θ(c') = δ`, that is,
`c' ∈ C_θ(δ)`, and `x = c' (w k₀)` with `w k₀ ∈ K`.

## The twisted norm condition

`O` is a commutative ring, `A` an `O`-algebra and `R` an `O`-subalgebra of `A`.
`subalgebraUnits R`, `subalgebraCentralizer R γ` (the subalgebra `R ∩ Z(γ)`) and
`subalgebraCentralizerCommRing` are those of
[`UnitarySubalgebraCoset`](UnitarySubalgebraCoset.md).

- `twistLinear_mul`: `α(xy) = α(y) α(x)` in `A`.
- `twistLinear_twistLinear_of_commute`, `twistLinear_commute`: on elements of `A` commuting with
  `N(δ)`, `α` is an involution and preserves commuting with `N(δ)`; both come from
  `σ.normCentralizerInvolution δ` of `UnitaryTwistedNorm`.
- `twistLinear_eq_apply_of_commute`: if `δ` commutes with `σ(τ)`, for instance if `τ` is central,
  then `α(τ) = σ(τ)`.
- `twistLinear_mem_subalgebraCentralizer`: if `σ` preserves `R` (`hσR`) and `δ, δ⁻¹ ∈ R`
  (`hδ`), then `α` maps `R ∩ Z(N(δ))` to itself.
- `twistSubalgebraCentralizerInvolution hcomm hσR hδ` is `α` restricted to `R ∩ Z(N(δ))`, a ring
  automorphism when elements of `R` commuting with `N(δ)` commute with each other (`hcomm`);
  multiplicativity is `α(xy) = α(y) α(x) = α(x) α(y)`
  (`twistSubalgebraCentralizerInvolution_apply`).
- `isUnitNormSurjective_twistSubalgebraCentralizer`: let `O` be a noetherian local ring,
  complete for its maximal ideal, with finite residue field, and `R` a finite `O`-module.
  Assume `hδ`, `hcomm`, `hσR`, a ring automorphism `c` of `O` with `σ(a · 1) = c(a) · 1` for all
  `a ∈ O` (`hc`), and `τ ∈ R ∩ Z(N(δ))`, `d ∈ R` with `(τ - α(τ)) d = 1 = d (τ - α(τ))`. Then
  every `α`-fixed unit of `R ∩ Z(N(δ))` is `α(w) w` for a unit `w` of `R ∩ Z(N(δ))`.

  Proof: the automorphism `s = α` of `B = R ∩ Z(N(δ))` sends `a · 1` to
  `δ c(a) δ⁻¹ = c(a) · 1`. The element `τ - α(τ)` commutes with `N(δ)`, hence so does its
  inverse `d`, so `τ - α(τ)` is a unit of `B`. `B` is a commutative `O`-algebra, finite as an
  `O`-module (`moduleFinite_subalgebraCentralizer`), and `s` is an involution; a ring
  automorphism of the local ring `O` preserves its maximal ideal `𝔪` (`isUnit_map_iff`), so
  `s` preserves `𝔪 B` (`map_mem_map_of_map_algebraMap_mem`). The theorem
  `isUnitNormSurjective_of_moduleFinite` of
  [`ModuleFiniteUnitNorm`](../Algebra/ModuleFiniteUnitNorm.md) applies.
- `exists_twistNorm_of_mem_subalgebraUnits`: under the same hypotheses, the twisted norm
  condition holds for `K = subalgebraUnits R`: every `u ∈ Z(N(δ)) ∩ subalgebraUnits R` with
  `α(u) = u` is `α(w) w` for some `w ∈ Z(N(δ)) ∩ subalgebraUnits R`. The elements `u` and
  `u⁻¹` lie in `B`, and the unit `w` of `B` given by the previous theorem, with its inverse, is a
  unit of `A` in `Z(N(δ)) ∩ subalgebraUnits R`.
- `isTwistedCosetCondition_inverseUnits_subalgebraUnits` (main theorem): under `hδ`, the coset
  condition at `N(δ)` for `subalgebraUnits R` in `Aˣ` (`hK`), and the hypotheses of
  `isUnitNormSurjective_twistSubalgebraCentralizer`,
  `IsTwistedCosetCondition σ.inverseUnits δ (subalgebraUnits R)` holds. It is
  `isTwistedCosetCondition_inverseUnits_of_units`, with `σ`-stability of `subalgebraUnits R`
  from `hσR` and the twisted norm condition from `exists_twistNorm_of_mem_subalgebraUnits`.

## The hypotheses

The module does not specialize these hypotheses to a matrix algebra; this section explains how
they are expected to arise. When `A` is a product of matrix algebras over local fields and
`R` the product of the integral matrix rings, the coset condition at `N(δ)` in `Aˣ` is the
`GL_n` statement for integral elements with unit discriminant
(`isTwistedCosetCondition_integral` in [the `GL_n` coset condition](IntegralCentralizerCoset.md)),
applied factor by factor to `N(δ)`; the hypothesis `hcomm` holds when each factor of `N(δ)`
has separable characteristic polynomial. For a central `τ ∈ R`, `σ(τ)` is central, so
`α(τ) = σ(τ)` by `twistLinear_eq_apply_of_commute`, and the element `τ` with `τ - σ(τ)`
invertible in `R` described in [`UnitarySubalgebraCoset`](UnitarySubalgebraCoset.md) for
unramified places serves here as well.

## Origin

That integral units of an unramified extension of local fields are norms of integral units is
Serre, *Local Fields*, Chapter V, §2, Proposition 3 b), its Corollary and Remark 1, printed
p. 82 (`serre-1979-local-fields`); it is the source of the twisted norm condition, through
[`ModuleFiniteUnitNorm`](../Algebra/ModuleFiniteUnitNorm.md). The reduction of the twisted
coset condition for `δ` to the coset condition at its norm `N(δ)` follows the usual treatment
of twisted orbital integrals of unit elements at good places in base change comparisons. The
form here, for an arbitrary algebra with involution and an integral subalgebra finite over a
complete local ring, is derived for the Library.
