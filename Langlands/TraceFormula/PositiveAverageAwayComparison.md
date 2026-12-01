# Canonical positive averages under an isomorphism of away groups

Let `H` and `G` be affine group schemes locally of finite type over a number field `F`, and
let `p₁`, `p₂` be finite places. Write `H(𝔸)^{away}` for the subgroup
`awayTwoFinitePlaces F H p₁ p₂` of adelic points that are trivial at `p₁` and `p₂`, and let
`e : H(𝔸)^{away} ≃ G(𝔸)^{away}` be an isomorphism of topological groups.

## Explicit split central tori

`exists_positiveAverage_awayScale`. Let `i_H : T_H → H` and `i_G : T_G → G` be central
homomorphisms from split tori satisfying the Library's character restriction hypotheses, with
positive point maps `P_H`, `P_G` (`positivePointMap`) and normalized positive Haar measures
`ρ_H`, `ρ_G` (`normalizedPositiveHaarMeasure`). Assume that the positive points lie in the
away groups and that `e` maps the image of `P_H` onto the image of `P_G`. Then there is a
constant `c > 0` such that for all functions `fw_H` on `H(𝔸)` and `fw_G` on `G(𝔸)` with
`fw_H(y) = fw_G(e y)` on the away group, and all `y ∈ H(𝔸)^{away}`,

`∫ fw_H(P_H(t) y) dρ_H(t) = c · ∫ fw_G(P_G(u) b) dρ_G(u)`,

where `b = normOneFactor (e y)` is the norm-one factor of `e y`. The integrals are total
Bochner integrals; no integrability is assumed. The same constant serves for lower Lebesgue
integrals: for all functions `hw_H` on `H(𝔸)` and `hw_G` on `G(𝔸)` with values in `[0, ∞]`
and `hw_H(y) = hw_G(e y)` on the away group, and all `y ∈ H(𝔸)^{away}`,

`∫⁻ hw_H(P_H(t) y) dρ_H(t) = c · ∫⁻ hw_G(P_G(u) b) dρ_G(u)`.

Proof. The map `τ = positiveFactor_G ∘ e ∘ P_H` is an isomorphism of topological groups from
the positive points of `T_H` onto those of `T_G` with `P_G ∘ τ = e ∘ P_H`: its inverse is
`positiveFactor_H ∘ e⁻¹ ∘ P_G`, and `positiveFactor ∘ P = id`
(`positiveFactor_positivePointMap`). The image of `ρ_H` under `τ` is a right invariant Haar
measure, hence `c • ρ_G` by uniqueness (`exists_eq_smul_of_isMulRightInvariant`). Writing
`e y = P_G(s) b` (`positivePointMap_mul_normOneFactor`), the integrand at `t` is
`fw_G(P_G(τ(t) s) b)`; change variables by `τ` and remove `s` by the right invariance of
`ρ_G`. The lower Lebesgue integrals are treated in the same way
(`lintegral_map_equiv`, `lintegral_smul_measure`, `lintegral_mul_right_eq_self`).

## Canonical averages

`canonicalNormOneLintegralAverage F H hH h` is the analogue of `canonicalNormOneAverage` for a
function `h` on `H(𝔸)` with values in `[0, ∞]`: at a norm-one point `x` it is the lower
Lebesgue integral `∫⁻ h(P(a) x) dρ(a)` over the positive points of the canonical split
component of the centre, for the measure `intrinsicPositiveHaarMeasure` used by
`canonicalNormOneAverage`.

`exists_canonicalAverage_awayScale`. Let `H` and `G` be connected reductive, let the
canonical positive subgroups (`RestrictionSplitCentre.canonicalSubgroup`) lie in the away
groups, and let `e` identify them: `e x` lies in the canonical subgroup of `G` if and only if
`x` lies in that of `H`. Let `q_H`, `q_G` be canonical norm-one projections. Then there is a
constant `c > 0` such that for all `fw_H`, `fw_G` with `fw_H(y) = fw_G(e y)` on the away group
and every `a` in the norm-one away group of `H`,

`canonicalNormOneAverage F H hH fw_H a = c · canonicalNormOneAverage F G hG fw_G (ē a)`,

where `ē = normOneAwayEquivOfCanonical e he q_H q_G` is the induced isomorphism of the
norm-one away groups. With the same constant, for all `hw_H`, `hw_G` with values in `[0, ∞]`
and `hw_H(y) = hw_G(e y)` on the away group,

`canonicalNormOneLintegralAverage F H hH hw_H a =
  c · canonicalNormOneLintegralAverage F G hG hw_G (ē a)`. It follows from the explicit statement applied to the canonical split
components (`canonicalSubgroup_eq_imageSubgroup`, `intrinsicPositiveHaarMeasure_eq`), since a
canonical norm-one projection sends a point to its norm-one factor.

The results are derived in the Library; they are not quoted from a source. The constant is the
ratio of the Haar measures on the split components of the centres of the two groups under the
identification of the groups outside the two places. It enters the constant of the trace
comparison between `GL_n` and the unit group on the quotients by the positive split centres.
Deligne–Kazhdan–Vignéras, *Représentations des algèbres centrales simples p-adiques*, 1984,
§B.1.a (printed p. 78), work instead with a fixed central character and compatible measures
(§A.1.a, printed pp. 41–42), and need no such constant.
