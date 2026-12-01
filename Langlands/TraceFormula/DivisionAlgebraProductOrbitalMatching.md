# Orbital integrals of locally matching restricted products at corresponding rational points

Let `F` be a number field, `A` a central division algebra over `F` of dimension `n²`,
`G = GL_n` and `D` the unit group scheme of `A`. Let `p₁ ≠ p₂` be finite places, with
division algebra charts `t_i : F_{p_i} ⊗ A ≃ Δ_i` at the two places and a structure
`C : DivisionAlgebraAwayCharts A n p₁ p₂` of split charts and compatible integral levels at
the other places.

## Linearity lemma

`canonicalNormOneAverage_const_mul`: the canonical average over the positive central
subgroup of `a · f` is `a` times the canonical average of `f`.

## Main theorem

`exists_productOrbitalScale` gives one constant `c > 0`, depending only on the charts and on
the Haar measures `m_i` on `GL_n(F_{p_i})` and `m_i'` on `Δ_iˣ`, with the following property.
Let `S ⊇ C.exceptional` be a finite set of finite places, `aInf` a function on
`GL_n(F_∞)`, `b p` functions on `GL_n(F_p)`, and `f₁'`, `f₂'` functions on `Δ₁ˣ`, `Δ₂ˣ` such that
`b p_i` and `f_i'` match in the sense of `AreMatching m_i m_i'`. Let `f` on `G(𝔸)` be the
restricted product of `aInf`, the `b p` for `p ∈ S`, and the indicators of `GL_n(O_p)` for
`p ∉ S` (`IsAdelicInfiniteFactorization`), and let `f'` on `D(𝔸)` be the restricted product
of `aInf` read in the chart at infinity, of local factors equal to `f_i'` in the charts
`t_i` at `p_i` and to `b p` in the split charts at the other places of `S`, and of the
indicators of the levels of `C` outside `S`. Then for all rational points `r` of `G` and `r'`
of `D` that correspond (`Corresponds F A`: `r` is regular elliptic, `r'` is regular, and the
characteristic polynomial of `r` is the reduced characteristic polynomial of `r'`), and for
all right invariant measures on the two centralizers in the norm-one groups, finite on
compact sets and positive on open sets, with compatible quotient measures and equal
covolumes of the rational centralizers,

`O_r(f¹) = O_{r'}((c · f')¹)`,

where `f¹` denotes the canonical average `canonicalNormOneAverage` and the orbital integrals
are taken in the norm-one groups with their Haar measures `Measure.haar`. The hypothesis
`hcpt` is the compactness of `D(F) \ D(𝔸)¹`.

The theorem also returns the two constants from which `c` is built, so that `c` can be
compared with other normalizations: there are `κ > 0` and `c₂ > 0` with `c = κ / c₂` such that

* there are Haar measures `μ_J` on the norm-one away group of `G` and `μ_J'` on that of `D`
  for which the Haar measure of `G(𝔸)¹` is the image of `(m₁ × m₂) × μ_J` under the
  decomposition `chartedNormOneDecomposition` with the charts `finiteMatrixChart`, the Haar
  measure of `D(𝔸)¹` is the image of `(m₁' × m₂') × μ_J'` under the decomposition with the
  charts `placeChart A p_i t_i`, and the image of `μ_J` under `Φ₁⁻¹` is `κ • μ_J'`, where
  `Φ₁ = C.normOneAwayHomeomorph` (both decompositions use the canonical norm-one
  projections `canonicalNormOneProjection`);
* for all functions `hw_D` on `D(𝔸)` and `hw_G` on `G(𝔸)` with values in `[0, ∞]` and
  `hw_D(y) = hw_G(C.awayHomeomorph y)` on the group away from `p₁`, `p₂`, and every `a` in
  the norm-one away group of `D`,
  `canonicalNormOneLintegralAverage F D hD hw_D a =
    c₂ · canonicalNormOneLintegralAverage F G hG hw_G (Φ₁ a)`.

## Proof

In the coordinates `chartedNormOneDecomposition` of the norm-one groups given by the two
places, `eq_mul_awayTestFactor` and `canonicalNormOneAverage_charted` write

`f¹ = b p₁ ⊗ b p₂ ⊗ W_G`,  `f'¹ = f₁' ⊗ f₂' ⊗ W_D`,

where `W_G`, `W_D` are the canonical averages of the exterior factors `awayTestFactor`. The
exterior factors correspond under the isomorphism of the groups away from the two places
(`awayTestFactor_awayHomeomorph`), so by `exists_canonicalAverage_awayScale` there is a
constant `c₂ > 0` with `W_D = c₂ · (W_G ∘ Φ₁)`, `Φ₁` the induced isomorphism of norm-one away
groups. The theorem `exists_divisionRationalOrbitalScale` gives `κ > 0` with

`O_r(b p₁ ⊗ b p₂ ⊗ W' ∘ Φ₁⁻¹) = O_{r'}(κ · f₁' ⊗ f₂' ⊗ W')`

for every exterior function `W'`, together with the measures `μ_J`, `μ_J'` and their
identities; `exists_canonicalAverage_awayScale` gives the identity for lower Lebesgue
averages with the same `c₂`. Taking `W' = W_G ∘ Φ₁` gives the claim with `c = κ / c₂`.
