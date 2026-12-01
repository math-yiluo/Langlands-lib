# The canonical average of a tensor with two finite local factors

Let `G` be an affine group scheme locally of finite type over a number field `F`, connected
reductive, and let `p₁ ≠ p₂` be finite places of `F`. Let `q` be a
`CanonicalNormOneProjection F G`, and let
`normOneTwoFinitePlaceDecomposition F G p₁ p₂ q hne` be the resulting isomorphism of
topological groups from `(G(F_{p₁}) × G(F_{p₂})) × A¹` onto the norm-one adelic group, where
`A¹` is the group of norm-one adelic points with trivial coordinates at `p₁` and `p₂`.

`canonicalNormOneAverage_twoFinitePlace` proves: for functions `f₁` on `G(F_{p₁})`, `f₂` on
`G(F_{p₂})` and a function `fw` on the adelic points that is invariant under right
multiplication by the inserted points at `p₁` and at `p₂`,

`canonicalNormOneAverage (z ↦ f₁(z_{p₁}) f₂(z_{p₂}) fw(z)) (D ((l₁, l₂), a)) =
  f₁(l₁) f₂(l₂) · canonicalNormOneAverage fw a`.

Here `canonicalNormOneAverage` is the integral over the positive points of the canonical
split central torus against `intrinsicPositiveHaarMeasure`; the Bochner integral is total, so
no integrability is assumed.

## Proof

The decomposition sends `((l₁, l₂), a)` to `q.proj(d) · a`, where `d` is the adelic point with
coordinates `l₁`, `l₂` at `p₁`, `p₂` and trivial coordinates elsewhere. The element
`q.proj(d) d⁻¹` lies in the kernel of `q.proj`, which is the canonical positive subgroup, so it
is the image `P(b)` of a positive point `b`. For a positive point `a'`,

`P(a') · q.proj(d) · a = P(a' b) · a · d`,

because `d` commutes with the points that are trivial at `p₁` and `p₂`. Positive points have
trivial coordinates at finite places (`atPlace_positivePointMap_mul`), so the two local
factors take the values `f₁(l₁)` and `f₂(l₂)`, and the invariance of `fw` removes `d`. The
right invariance of the positive Haar measure (`normalizedPositiveHaarMeasure`, identified
with the intrinsic measure by `intrinsicPositiveHaarMeasure_eq`) removes `b`.

This is the two-place form of `finitePlacePositiveTensor`, derived in the Library. It is an
internal step of the factorization of global orbital integrals of factorizable functions into
local ones (Deligne–Kazhdan–Vignéras, *Représentations des algèbres centrales simples
p-adiques*, 1984, §A.1.c, printed p. 44; Getz–Hahn, *An Introduction to Automorphic
Representations*, 2024, Lemma 17.8.3, printed pp. 463–464).
