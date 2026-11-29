# Compact elliptic neighborhoods for split orbit cutoffs

## Setting

Let `K` be a number field, `L` a field that is a `K`-algebra, `v` a finite
place of `K`, `F = K_v` the completion, and `B = F ⊗_K L` the local base
change algebra `LocalBaseChangeAlgebra K L (Sum.inr v)`. Fix `σ : L ≃ₐ[K] L`
and natural numbers `m`, `n`. The statement
`RationalSplitCutoffNeighborhoodsStatement K L v m n` quantifies over

* an `F`-algebra isomorphism `c : B ≃ F^(m+1)`, the chosen splitting, and
* the hypothesis that `c` carries the localized automorphism `id ⊗ σ`
  (`localGalois K L σ (Sum.inr v)`) to the forward cyclic shift
  `splitCyclicShift F (m + 1)`, that is `(x_i) ↦ (x_{i+1})` with indices
  modulo `m + 1`:
  `c ((id ⊗ σ) z) = splitCyclicShift F (m + 1) (c z)` for every `z ∈ B`.

The second hypothesis fixes the order of the coordinates. A splitting of the
algebra alone determines the factors only up to permutation, and the product
of the coordinates in an arbitrary order need not be conjugate to the norm.
The cyclic order is the one in the ordered-product formula for the norm at a
split place: Arthur–Clozel (1989), Ch. 1, §5, and Henniart–Lemaire (2011),
II.2.15.

Let `δ ∈ GL_n(B)` and `γ ∈ GL_n(F)` be norm associated,
`IsNormAssociated (id ⊗ σ) (m + 1) δ γ`, with `γ` regular elliptic. Write
`(δ_0, …, δ_m) ∈ GL_n(F)^(m+1)` for the coordinates of `δ` under `c`, in Lean
`splitGLCoordinates F n (m + 1) (localSplitGLEquiv K L v m n c δ)`, and
`P = δ_0 δ_1 ⋯ δ_m` for their product in this order.

## Statement

There are `a ∈ GL_n(F)`, a set `upper ⊆ GL_n(F)^(m+1)` and a set
`lower ⊆ GL_n(F)` such that

* `a γ a⁻¹ = P`;
* `upper` is compact and clopen, contains `(δ_0, …, δ_m)`, and the ordered
  product of every tuple in `upper` is regular elliptic;
* `lower` is compact and clopen, contains `P`, and consists of regular
  elliptic elements.

The first clause is oriented so that precomposing a function `f` on `GL_n(F)`
with `g ↦ a g a⁻¹` gives a function whose value at `γ` is `f(P)`. The center
of `upper` is the coordinate tuple of `δ`, and the center of `lower` is `P`,
which in general differs from `γ` by the conjugation with `a`.

## Proof

The theorem `rationalSplitCutoffNeighborhoods` proves the statement. Since `c`
is equivariant for `id ⊗ σ` and the cyclic shift,
`localSplitGLEquiv_normAssociated` transports the norm association to the
split algebra `F^(m+1)` and gives `b ∈ GL_n(F^(m+1))` conjugating the cyclic
norm of the transported `δ` to the diagonal image of `γ`. Reading the
coordinate at index zero, `splitAssociatedNorm_coordinate` gives
`a⁻¹ P a = γ` with `a` the zeroth coordinate of `b`, hence `a γ a⁻¹ = P`.

Regular ellipticity is invariant under conjugation
(`isRegularElliptic_mul_conj_inv_iff`), so `P` is regular elliptic. The
regular elliptic locus of `GL_n(F)` is open (`isOpen_regularElliptic`; `F` has
characteristic zero), and the ordered product `GL_n(F)^(m+1) → GL_n(F)` is
continuous, being the first component of the inverse of
`splitProductFiberChart`. The group `GL_n(F)` is Hausdorff, locally compact
and totally disconnected, and so is its finite power, so
`exists_isCompact_isClopen_subset` gives a compact clopen neighborhood of the
tuple inside the preimage of the regular elliptic locus, and a compact clopen
neighborhood of `P` inside the locus.

## Use

The two sets are bounds for cutoff test functions at an auxiliary split
place, in the small-support argument of Arthur–Clozel (1989), Ch. 1, §4, and
Henniart–Lemaire (2011), I.6.7–8: they are the neighborhoods required by
`finitePlaceOrbitIsolation` and `adelicOrbitIsolation`.
