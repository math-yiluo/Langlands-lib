# The integral coset condition for the unitary group of an algebra with involution

The module `Langlands.TraceFormula.UnitarySubalgebraCoset` proves that the integral coset
condition descends from the unit group `Aˣ` of an algebra with involution `σ` to its unitary
group `U`. Let `γ ∈ U` and let `K` be a subgroup of `Aˣ` preserved by `σ`. Assume the coset
condition in `Aˣ`: every `x ∈ Aˣ` with `x⁻¹ γ x ∈ K` lies in `Z(γ) K`. Assume also the norm
condition: every `σ`-fixed `u ∈ Z(γ) ∩ K` is `σ(w) w` for some `w ∈ Z(γ) ∩ K`. Then every
`x ∈ U` with `x⁻¹ γ x ∈ U ∩ K` lies in `U_γ (U ∩ K)`, where `U_γ` is the centralizer of `γ` in
`U`. The general descent theorem assumes both the coset condition in `Aˣ` and the norm
condition. For `K = R^×`, the units of an `O`-subalgebra `R` preserved by `σ`, the
finite-subalgebra theorem assumes the coset condition in `Aˣ` and proves the norm condition
from explicit finite-ring hypotheses (`R` finite over a complete noetherian local ring `O` with
finite residue field, `R ∩ Z(γ)` commutative, `σ` acting on scalars through a ring automorphism
of `O`, and an element `τ ∈ R ∩ Z(γ)` with `τ - σ(τ)` invertible in `R`; see
[The norm condition](#the-norm-condition)).
The coset conditions are one inclusion, the form of `IsTwistedCosetCondition`; the sets need
not be equal, since `1 ∈ U_γ (U ∩ R^×)` while `γ` itself may lie outside `R^×`. The reverse
inclusion holds when `γ ∈ U ∩ R^×` (for `x = c k`, `x⁻¹ γ x = k⁻¹ γ k`), but it is not stated
in the module. Matrix
algebras over a field are not assumed: `A` is any ring, for instance a product of matrix
algebras whose factors the involution permutes. For matrix algebras over a field the same
argument appears in [`UnitaryIntegralCoset`](UnitaryIntegralCoset.md) and
[`UnitaryIntegralNorm`](UnitaryIntegralNorm.md).

## Setting

`k` is a commutative ring, `A` a `k`-algebra and `σ : AlgebraInvolution k A` a `k`-linear
involution of `A` reversing products, `σ(xy) = σ(y) σ(x)`. Its unitary group is
`U = σ.unitary`, the units `x` with `x σ(x) = 1`; `σ.units` is `σ` on `Aˣ`. For `γ` in a group
`G`, `twistedCentralizer (MonoidHom.id G) γ` is the centralizer `Z(γ)` of `γ` in `G`, and
`IsTwistedCosetCondition (MonoidHom.id G) γ K` says that every `x ∈ G` with `x⁻¹ γ x ∈ K` is
`c k` with `c ∈ Z(γ)` and `k ∈ K`.

## Unitary units

In the namespace `Langlands.Shimura.AlgebraInvolution`:

- `units_eq_inv_of_mem_unitary`: a unitary unit `x` satisfies `σ(x) = x⁻¹`.
- `mem_unitary_of_units_eq_inv`: conversely, a unit with `σ(x) = x⁻¹` is unitary.

## The correction step

- `val_mul_eq_of_mem_twistedCentralizer`: a unit `v` centralizing `γ` in `Aˣ` satisfies
  `γ v = v γ` in `A`.
- `units_mem_twistedCentralizer_of_mem_unitary`: for unitary `γ`, `σ` maps `Z(γ)` to itself.
  Applying `σ` to `c⁻¹ γ c = γ` gives `σ(c) γ⁻¹ σ(c)⁻¹ = γ⁻¹`, whose inverse is
  `σ(c) γ σ(c)⁻¹ = γ`.
- `isTwistedCosetCondition_unitary_of_units`: let `K` be a subgroup of `Aˣ` stable under `σ`
  and `γ ∈ U`. Assume the coset condition for `γ` and `K` in `Aˣ` (`hK`), and that every
  `σ`-fixed `u ∈ Z(γ) ∩ K` is `σ(w) w` for some `w ∈ Z(γ) ∩ K` (`hnorm`). Then the coset
  condition holds in `U` for `γ` and `U ∩ K` (the preimage of `K` under the inclusion
  `U → Aˣ`).

  Proof: let `x ∈ U` with `x⁻¹ γ x ∈ K`. By `hK`, `x = c k₀` with `c ∈ Z(γ)` and `k₀ ∈ K`.
  From `σ(x) = x⁻¹` one gets `σ(c) c = σ(k₀)⁻¹ k₀⁻¹`, a `σ`-fixed element of `Z(γ) ∩ K`, so
  `σ(c) c = σ(w) w` with `w ∈ Z(γ) ∩ K`. Then `c' = c w⁻¹` satisfies `σ(c') = c'⁻¹`, so
  `c' ∈ U ∩ Z(γ)`, and `x = c' (w k₀)` with `w k₀ = c'⁻¹ x ∈ U ∩ K`.

## The norm condition

`O` is a commutative ring, `A` an `O`-algebra and `R` an `O`-subalgebra of `A`.

- `subalgebraUnits R` is the subgroup of units `u` of `A` with `u` and `u⁻¹` in `R`
  (`mem_subalgebraUnits`).
- `subalgebraCentralizer R γ` is the subalgebra `R ∩ Z(γ)`; `mem_subalgebraCentralizer`: `x`
  lies in it iff `x ∈ R` and `γ x = x γ`.
- `subalgebraCentralizerCommRing R γ hcomm` is the commutative ring structure on
  `R ∩ Z(γ)` when elements of `R` commuting with `γ` commute with each other (`hcomm`).
- `moduleFinite_subalgebraCentralizer`: over a noetherian `O`, `R ∩ Z(γ)` is a finite
  `O`-module when `R` is, as a submodule of `R`.
- `map_mem_subalgebraCentralizer`: if `σ` preserves `R` (`hσR`) and `γ` is a unitary unit, `σ`
  maps `R ∩ Z(γ)` to itself, because `σ(γ) = γ⁻¹`.
- `subalgebraCentralizerInvolution hcomm hσR hγ` is `σ` restricted to `R ∩ Z(γ)`, a ring
  automorphism because `R ∩ Z(γ)` is commutative (`subalgebraCentralizerInvolution_apply`).
- `isUnitNormSurjective_subalgebraCentralizer`: let `O` be a noetherian local ring, complete
  for its maximal ideal, with finite residue field, and `R` a finite `O`-module. Assume
  `γ ∈ U` (`hγ`), used to restrict `σ` to `R ∩ Z(γ)`, `hcomm` and `hσR`, a ring automorphism `c` of `O` with `σ(a · 1) = c(a) · 1` for all `a ∈ O` (`hc`),
  and `τ ∈ R ∩ Z(γ)`, `d ∈ R` with `(τ - σ(τ)) d = 1 = d (τ - σ(τ))`. Then every `σ`-fixed unit
  of `R ∩ Z(γ)` is `σ(w) w` for a unit `w` of `R ∩ Z(γ)`.

  Proof: `d` commutes with `γ`, being the inverse of `τ - σ(τ)`, which commutes with `γ`; so
  `τ - σ(τ)` is a unit of `B = R ∩ Z(γ)`. The ring `B` is a commutative `O`-algebra, finite as
  an `O`-module, with the involutive automorphism `s` induced by `σ`, which sends `a · 1` to
  `c(a) · 1`. A ring automorphism of the local ring `O` preserves its maximal ideal `𝔪`
  (`isUnit_map_iff`), so `s` preserves `𝔪 B` (`map_mem_map_of_map_algebraMap_mem`). The theorem
  `isUnitNormSurjective_of_moduleFinite` of
  [`ModuleFiniteUnitNorm`](../Algebra/ModuleFiniteUnitNorm.md) applies.
- `exists_norm_of_mem_subalgebraUnits`: under the same hypotheses, every `σ`-fixed
  `u ∈ Z(γ) ∩ subalgebraUnits R` is `σ(w) w` for some `w ∈ Z(γ) ∩ subalgebraUnits R`: the
  elements `u` and `u⁻¹` lie in `R ∩ Z(γ)`, and the unit `w` of `R ∩ Z(γ)` given by the previous
  theorem, with its inverse, is a unit of `A` in `Z(γ) ∩ subalgebraUnits R`.
- `isTwistedCosetCondition_unitary_subalgebraUnits` (main theorem): for `γ ∈ U`, under the
  coset condition for `γ` and `subalgebraUnits R` in `Aˣ` and the hypotheses above, the coset
  condition holds in `U` for `γ` and `U ∩ subalgebraUnits R`. It is
  `isTwistedCosetCondition_unitary_of_units`, with `σ`-stability of `subalgebraUnits R` from
  `hσR` (as `σ(u)⁻¹ = σ(u⁻¹)`) and the norm condition from
  `exists_norm_of_mem_subalgebraUnits`.

## The hypotheses

The coset condition in `Aˣ` is the `GL_n` statement for integral elements with unit
discriminant (`isTwistedCosetCondition_integral` in
[the `GL_n` coset condition](IntegralCentralizerCoset.md)), applied factor by factor when `A` is
a product of matrix algebras. The hypothesis `hcomm` holds when each factor of `γ` has separable
characteristic polynomial, by `KottwitzLocal.commute_of_separable_charpoly`.

The element `τ` is where unramifiedness enters. When `A = ∏ M_n(K_w)` with `σ` exchanging the
factors at `w` and `w̄` for `w ≠ w̄` and acting through the Galois conjugation of an unramified
quadratic extension `K_w / K_w^σ` at `w = w̄`, and `R = ∏_w M_n(𝒪_{K_w})` is the full product
of the integral matrix rings, a central `τ ∈ R` can be taken with components `1` at one place
and `0` at the other of each exchanged pair, and with an integral component of residue class not
fixed by the conjugation at each `w = w̄`. Then `τ - σ(τ)` has components `±1` at exchanged
places and a unit of `𝒪_{K_w}` at fixed places, so its inverse `d` again lies in `R`. For a
smaller `σ`-stable order the tuple need not exist: in `ℤ₃ × ℤ₃` with the swap, the order
`{(a, b) : a ≡ b mod 3}` excludes `(1, 0)`, and every difference `τ - σ(τ)` there has both
components divisible by `3`. If some `K_w / K_w^σ` is ramified, no central integral `τ` has `τ - σ(τ)` invertible in
`R`, since the conjugation acts trivially on the residue field. This module assumes `τ` and
`d` and does not carry out that construction.

## Origin

That integral units of an unramified extension of local fields are norms of integral units is
Serre, *Local Fields*, Chapter V, §2, Proposition 3 b), its Corollary and Remark 1, printed
p. 82 (`serre-1979-local-fields`). Its use for the integral coset condition of unit elements at
good places is standard in comparisons of trace formulas. The form here, for an arbitrary
algebra with involution and an integral subalgebra finite over a complete local ring, is
derived for the Library from [`ModuleFiniteUnitNorm`](../Algebra/ModuleFiniteUnitNorm.md).
