# The scale in the comparison of rational orbital integrals

Let `F` be a number field, `A` a central division algebra over `F`, `D` its unit group scheme
and `G = GL_n` with `n > 0`, both connected reductive. Let `p₁ ≠ p₂` be finite places, `C` a
`DivisionAlgebraAwayCharts A n p₁ p₂`, and `q_D`, `q_G` canonical norm-one projections. Let
`c₁, c₂` be isomorphisms of topological groups from the local points of `G` at `p₁`, `p₂`
onto groups `X₁`, `X₂`, and `c₁', c₂'` from the local points of `D` onto `X₁'`, `X₂'`; the four
groups are locally compact, Hausdorff, second countable, with Borel σ-algebras and right
invariant Haar measures `μ₁, μ₂, μ₁', μ₂'`. Write

* `DG = chartedNormOneDecomposition q_G hne c₁ c₂` and
  `DD = chartedNormOneDecomposition q_D hne c₁' c₂'` for the decompositions of the two norm-one
  adelic groups into the two charted local groups and the norm-one away groups;
* `Φ₁ = C.normOneAwayHomeomorph` for the isomorphism of the norm-one away groups of `D` and
  `G`.

`exists_rationalOrbitalScale` proves that there is a constant `κ > 0`, depending only on these
data, with the following property. Let `r` be a rational point of `G` and `r'` a rational point
of `D` that correspond (`Corresponds F A`), and put `δ = rationalNormOne r`,
`δ' = rationalNormOne r'`. Let `Ψ₁`, `Ψ₂` be isomorphisms of topological groups between the
centralizers of the first, respectively second, local components of `δ` and `δ'` such that,
for all rational points `z = P(r)` of `G` and `z' = P(r')` of `D` given by a common polynomial
`P ∈ F[X]`, `Ψᵢ` sends the `i`-th local component of `z` to the `i`-th local component of `z'`
(whenever the former centralizes the component of `δ`). Let `fᵢ` on `Xᵢ` and `fᵢ'` on `Xᵢ'`
match at the components of `δ`, `δ'` through `Ψᵢ` for the measures `μᵢ`, `μᵢ'`
(`OrbitalMatchingVia`), and let the centralizer of `δ` in the norm-one group be commutative.
Then for every function `W'` on the norm-one away group of `D`, all right invariant measures
on the centralizers of `δ` and `δ'` that are finite on compact sets and positive on open sets,
all quotient measures `ν`, `ν'` compatible with them and the Haar measures of the two norm-one
groups, and all quotient measures `νR`, `νR'` of the centralizers by their rational points
compatible with the counting measures, with `νR` of finite total mass equal to that of `νR'`,

`orbitalIntegral δ ν (y ↦ f₁(y₁) f₂(y₂) W'(Φ₁⁻¹ y_A)) =
  orbitalIntegral δ' ν' (y ↦ κ · f₁'(y₁) f₂'(y₂) W'(y_A))`,

where `(y₁, y₂, y_A)` are the coordinates of `y` in `DG`, respectively `DD`.

The constant is returned with the measures that define it: there are Haar measures `μ_J` on the
norm-one away group of `G` and `μ_J'` on that of `D` such that the Haar measure of the norm-one
group of `G` (`Measure.haar`) is the image of `(μ₁ × μ₂) × μ_J` under `DG`, that of `D` is the
image of `(μ₁' × μ₂') × μ_J'` under `DD`, and the image of `μ_J` under `Φ₁⁻¹` is `κ • μ_J'`.

## Proof

Apply `exists_orbitalIntegralScale` to `DG`, `DD` and `ψ = Φ₁⁻¹`; this fixes `κ` and gives
the measures `μ_J`, `μ_J'` with their three identities. For
corresponding `r`, `r'`, `exists_awayConjugator` gives an element `h` of the away group of `G`
conjugating the away component of `r` to the image of that of `r'`; let `x` be its norm-one
projection. By `normOneAwayHomeomorph_symm_conj_awayFactor` (with `P = X`), `ψ` sends the
conjugate by `x` of the away coordinate of `δ` to the away coordinate of `δ'`. The subgroups
are the rational norm-one subgroups, which are discrete, and the relation is
`RationalPartners r r'`: every rational element of either centralizer has a partner
(`exists_rationalPartner_of_split`, `exists_rationalPartner_of_division`), and for partners
`z = P(r)`, `z' = P(r')` the local components correspond under `Ψ₁`, `Ψ₂` by hypothesis and the
away coordinates correspond under conjugation by `x` followed by `ψ`, again by
`normOneAwayHomeomorph_symm_conj_awayFactor`.

## Origin

The results are derived in the Library; they are not quoted from a source. They compare the
global orbital integrals of factorizable functions at corresponding rational elements of `GL_n`
and of a division algebra, with the measures on the centralizers normalized by the volumes of
their rational quotients. This comparison is the geometric input of the global trace comparison
of Deligne–Kazhdan–Vignéras, *Représentations des algèbres centrales simples p-adiques*, 1984,
§B.1.a (printed p. 78). Their global orbital integrals factor into local ones (§A.1.c, printed
p. 44; Getz–Hahn, *An Introduction to Automorphic Representations*, 2024, Lemma 17.8.3, printed
pp. 463–464). The constant `κ` compares the Haar measures of the two adelic groups outside the
two places; Deligne–Kazhdan–Vignéras choose these measures compatible instead.
