# Products of local coefficients on a finite block and its complement

In the proof of Corollary 13.8 of Godement and Jacquet, *Zeta Functions
of Simple Algebras*, LNM 260 (1972), printed pp. 180–181, the coefficient
in the global zeta integral is a product of local coefficients. The Lemma
of Deligne, Kazhdan and Vignéras, *Représentations des algèbres centrales
simples p-adiques* (1984), B.1.e, printed pp. 80–81, compares two global
functional equations written with partial `L`-functions and
`ε`-factors. For a comparison written with global zeta integrals, this
module splits a product of local coefficients into the factors at a
finite set `S` of finite places and a factor on the complementary group,
for an affine group scheme `G` over a number field `F`.

## Definition

For local functions `c p` on `G(F_p)`, one for each finite place `p`, and
a function `α` on the archimedean adelic points,
`adelicCoefficientProduct F G c α a` is
`(∏ᶠ p, c p (a_p)) · α(a_∞)` for an adelic point `a`. Here `∏ᶠ` is the
product over the finite places, equal to `1` when the multiplicative
support of the factors is infinite.

## Results

Let `C = finiteFactorComplement F G (finitePlaceSelection F S)` be the
subgroup of adelic points with trivial components at the places of `S`,
and `insertFiniteFactors` the map from `∏_{p ∈ S} G(F_p)` to the adelic
points.

- `adelicCoefficientProduct_insert`: suppose `c p 1 = 1` for every `p`
  and, at every adelic point `a`, the family `p ↦ c p (a_p)` has finite
  multiplicative support. Then for `z = (z_p)_{p ∈ S}` and `k ∈ C`,
  the product at `insertFiniteFactors z · k` is
  `(∏_{p ∈ S} c p (z_p))` times the product at `k`.
- `adelicCoefficientProduct_insert_inv`: under the same hypotheses, the
  product at `(insertFiniteFactors z · k)⁻¹` is
  `(∏_{p ∈ S} c p (z_p⁻¹))` times the product at `k⁻¹`.
- `adelicCoefficientProduct_complement_eq`: if `c' p 1 = 1` and
  `c p 1 = 1` for every `p` and `c p = c' p` for every `p ∉ S`, then the
  products for `c` and `c'` agree on `C`.

## Proof

The inserted point has components `z_p` at `p ∈ S` and is trivial at all
other places, including the archimedean ones, while `k` is trivial at the
places of `S`. Hence at each finite place the local factor of the product
point is the product of the factors of the two points, and the finite
product splits by `finprod_mul_distrib`. The factors of the inserted
point have support in `S`. For the inverse, the splitting isomorphism
`finiteFactorSplitting` is a group homomorphism, so the inverse of
`insertFiniteFactors z · k` is `insertFiniteFactors z⁻¹ · k⁻¹`. For the
last result, both families agree at the places of `S` because `k` is
trivial there, and by hypothesis at the other places.
