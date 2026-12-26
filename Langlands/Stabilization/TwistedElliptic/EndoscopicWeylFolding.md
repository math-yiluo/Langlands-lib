# Products of orthogonal reflections along an orbit of a torus automorphism

Module `Langlands.Stabilization.TwistedElliptic.EndoscopicWeylFolding`, namespace
`Langlands.Stabilization.TwistedElliptic.WeylFolding`.

Let `T` be a commutative group scheme over a field `k` and `Θ` an automorphism of `T`. `Θ`
acts on characters by `χ ↦ Θ⁻¹ ≫ χ` and on cocharacters by `ν ↦ ν ≫ Θ`. For a character
`χ` and a cocharacter `ν`, `χ ≫ ν` is an endomorphism of `T`.

## Lattice identities

- `comp_comp_eq_zero`: `(χ ≫ ν) ≫ (χ' ≫ ν') = 0` when `⟨χ', ν⟩ = 0`. These endomorphisms
  multiply like matrix units.
- `iterate_comp_add`, `iterate_comp_sub`, `iterate_add_comp`: the iterates of pre- and
  postcomposition are additive.
- `latticePairing_iterate`: the same number of iterates on both sides preserves the pairing
  (`latticePairing_congr`).
- `iterate_comp_of_comp_eq`: if `Θ ≫ N = N`, then the iterates `ν ≫ Θⁿ` satisfy
  `(ν ≫ Θⁿ) ≫ N = ν ≫ N`.
- `sum_range_shift` and `sum_range_mul`: for an `ℓ`-periodic sequence, a sum over a full
  period does not change under a shift, and a sum over `p · q` terms with period `p` is `q`
  times the sum over one period.
- `comp_sum_orbit`: if `χ` and `ν` are fixed by the `K`-th iterates, the sum
  `∑_{m<K} Θ^{-m}χ ≫ ν Θ^m` of matrix units along the orbit commutes with `Θ`. Conjugation
  by `Θ` shifts the summands cyclically.

## Normalizing points

Let `i : T → G` be a torus in an affine group with a root datum `P` (`IsRootDatumOf i P`),
with `T` split.

- `exists_isNormalizingPoint_one_sub_sum`: let `(α_m, α_m^∨)`, `m < K`, be roots and coroots of
  `P` with `⟨α_b, α_a^∨⟩ = 0` for `a < b`. Then some point normalizes `i` through an
  automorphism `σ` with `σ = 1 - ∑_{m<K} α_m ≫ α_m^∨`. The proof is by induction on `K`. Each
  step multiplies by the normalizing point of a root reflection
  (`IsRootDatumOf.exists_normalizing_latticeReflectionIso`). The orthogonality condition kills
  the cross terms by `comp_comp_eq_zero`.
- `exists_index_transport`: suppose `ΘG` is an automorphism of `G` with
  `i ≫ ΘG = Θ ≫ i`, and the Weyl image is finite. Then `Θ` permutes the roots of `P`
  together with their coroots: for each `j` there is `j'` with root `Θ⁻¹ ≫ α_j` and coroot
  `α_j^∨ ≫ Θ`. The transported root datum (`IsRootDatumOf.torusTransport`) has the same
  roots. Its coroot agrees with the coroot of `P` by
  `IsRootDatumOf.coroot_eq_of_normalizing_latticeReflectionIso`.
- `exists_index_iterate`: the same for every iterate of `Θ`.
