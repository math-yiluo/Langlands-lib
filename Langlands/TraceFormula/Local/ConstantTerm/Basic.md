# The normalized constant term on a twisted Levi space

## Source and the formula used

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1, §I.3.1, printed
pp. 56–57 (`moeglin-waldspurger-2016-twisted-stabilization-1`), fix a twisted space `G̃` under
`G`, a character `ω` of `G(F)`, a Levi space `M̃` with parabolic space `P̃ = M̃ U`, a maximal
compact subgroup `K` in good position relative to `M`, and Haar measures on `G(F)` and `M(F)`.
They derive a measure on `U(F) × K` from the Iwasawa integration formula (the module
`Langlands.TraceFormula.Local.ConstantTerm.Iwasawa`) and define the normalized constant term
`f_{M̃,ω}` of a test function `f` on `G̃(F)`.

This module uses the formula of Waldspurger, *La formule des traces locale tordue*, §5.4
p. 125, arXiv:1205.1100v2 (`waldspurger-2012-formule-traces-locale-tordue`):

$$
 f_{M,\omega}(y)=\delta_P(y)^{1/2}\int_{U\times K}\omega(k)\,f(k^{-1}\,y\,u\,k)\,du\,dk ,
 \qquad y\in \widetilde M(F).
$$

The formula printed on p. 56 of Mœglin–Waldspurger is
`f_{M̃,ω}(γ) = ∫_{U(F)×K} f(k⁻¹u⁻¹γuk) ω⁻¹(k) du dk`: it conjugates by `uk`, carries `ω(k)⁻¹`
and has no factor `δ_P^{1/2}`. Read literally as a definition it diverges: in untwisted `GL₂` over a nonarchimedean field, with
the upper triangular Borel subgroup, `K = GL₂(𝒪)`, `ω = 1`, `y = 1` and `f = 1_K`, the integrand
`f(k⁻¹u⁻¹ y u k)` is identically `1` on `U × K`, and `U ≅ (F, +)` has infinite measure. The page
`Langlands/Endoscopy/SimultaneousTransfer/ParabolicIntegral.md` records the same discrepancy for
the Schwartz–Bruhat version of the constant term. When `ω` is trivial on the integrating
centralizer, the factor `ω(k)` agrees with the weight `ω(x)` in the twisted orbital integral
`SimultaneousTransfer.orbital`. This gives the orbital identity below without a correction factor.

## The twisted Levi chart

`LeviChart B C` extends `IwasawaChart G M` (the Iwasawa decomposition `G = i(M) U K`) by a
twisted space `C : TwistedSpace M Y` (standing for `M̃(F)`) and its embedding into the twisted space
`B : TwistedSpace G X` (standing for `G̃(F)`):

- `ambient`, `leviTopological`: both twisted spaces are topological;
- `j : Y → X` with `left` and `right`: `j(m · y) = i(m) · j(y)` and `j(y · m) = j(y) · i(m)`;
- `product`: `(y, u) ↦ j(y) u` is a closed embedding of `Y × U` into `X`; its image is the
  parabolic space `P̃(F) = M̃(F) U(F)`, closed in `G̃(F)`;
- `stable`: the twisted adjoint automorphism `B.ad (j y)`, defined by `δ g = ad(δ)(g) δ`, maps
  `U` onto `U` (for every `g`, `ad(j y)(g) ∈ U ↔ g ∈ U`). This is the statement that every
  `y ∈ M̃(F)` normalizes `U`.

`LeviChart.adU y` is the restriction of `B.ad (j y)` to `U`, a continuous group automorphism
(its continuity comes from `TwistedSpace.continuousAd`). The instances
`IwasawaChart.borelSpaceRadical`, `borelSpaceCompact`, `secondCountableRadical` and
`secondCountableCompact` equip `U` and `K` with the subspace Borel structure and countability.

## The modulus and the constant term

`LeviChart.modulus y` is `MeasureTheory.mulEquivHaarChar (adU y)`. Mathlib's convention is
`map φ μ = (mulEquivHaarChar φ)⁻¹ • μ` for a Haar measure `μ`, that is `μ(φ(E)) =
mulEquivHaarChar φ · μ(E)`. So `modulus y` is the factor by which `u ↦ y u y⁻¹` multiplies the
volumes of subsets of `U`: the modulus `δ_P(y) = |det Ad(y)|_{𝔲}|` of the source.

`LeviChart.constantTerm dg dm ω f y` is

`√(modulus y) · ∫_{U × K} ω(k) f(k⁻¹ (j(y) u) k) d(radicalMeasure dg dm)`,

where `B.conj k x = k⁻¹ x k` and `IwasawaChart.radicalMeasure dg dm` is the measure on `U × K`
specified, from `dg` and `dm`, by the Iwasawa formula of the module `Iwasawa`. This is the
displayed formula above, with the derived measure of Mœglin–Waldspurger p. 56. It is defined for
every function `f : X → ℂ`; the Bochner integral is `0` when the integrand is not integrable.

`LeviChart.commutator y u = (adU y)⁻¹(u⁻¹) · u`. It is the `U`-coordinate of `u⁻¹ j(y) u`:
from `j(y) v = ad(j y)(v) j(y)` one gets `u⁻¹ j(y) u = j(y) · (adU y)⁻¹(u⁻¹) · u`.
`LeviChart.Jacobian p a` says that `a > 0` and that for every `m ∈ M` the map
`u ↦ commutator (m⁻¹ p m) u` sends every Haar measure `du` on `U` to `a⁻¹ du`. For a point
`p ∈ M̃(F) ∩ G̃_reg(F)`, regular in `G̃` and not only in `M̃`, this map is a bijection of `U(F)`
and `a` is the absolute value of the determinant of `1 - Ad(p)⁻¹` on the Lie algebra of `U`.
Regularity in `M̃` alone is not enough: at the identity of the diagonal torus of `GL₂`, which is
regular in the torus, the commutator map is constant. As `commutator (m⁻¹ p m)` is the
conjugate of `commutator p` by the automorphism `ad(i m)` of `U`, its Jacobian does not depend on
`m`; the predicate asks for all `m` so that it can be used under the orbital integral without
that argument.

## Statements

The module contains six statements and does not prove them.

`ConstantTermCompactStatement`. For Hausdorff, locally compact, second countable groups and
Hausdorff twisted spaces, a continuous character `ω` and a continuous compactly supported `f`,
the integrand of the constant term is integrable at every `y`, and `constantTerm dg dm ω f` is
continuous with compact support on `Y`. Support: if `f` vanishes outside a compact `Ω`, the
integrand at `y` vanishes unless `j(y) u ∈ K Ω K`, a compact set, and `product` makes the set of
such `(y, u)` compact in `Y × U`. Continuity follows from the continuity of `f`, `ω` and the
modulus (`Langlands.Haar.automorphismHaarModulusContinuity` gives continuity of
`mulEquivHaarChar` along a jointly continuous family of automorphisms).

`ConstantTermMesStatement`. Multiplying `dg` by `a ≠ 0` and `dm` by `b ≠ 0` multiplies the
constant term by `a / b`. The measure on `U × K` scales by `a / b` (the scaling clause of
`IwasawaMeasureStatement`). Equivalently, `f ⊗ dg ↦ f_{M,ω} ⊗ dm` is a well defined map from
`C_c(X) ⊗ Mes(G)` to `C_c(Y) ⊗ Mes(M)` that does not depend on the choice of `dm`: this is the
form `I(G̃(F), ω) ⊗ Mes(G(F)) → I(M̃(F), ω) ⊗ Mes(M(F))` in which Mœglin–Waldspurger use the
constant term on p. 57.

`ConstantTermOrbitalStatement`. Let `p ∈ Y`, let `A ≤ M` and `H ≤ G` be closed subgroups
centralizing `p` and `j(p)`, identified by a topological isomorphism `e` that restricts `i` and
carries the Haar measure of `A` to that of `H`, with `OrbitMeasure` data (quotient measures on
`A\M` and `H\G` compatible with `dm` and `dg`). Assume `Jacobian p a` and
`d_G = d_M δ_P(p)^{1/2} a`. Take a continuous character `ω` trivial on `U` and a continuous
compactly supported `f`. Assume that `SimultaneousTransfer.weightedOrbit` at `j(p)` is integrable
for the chosen quotient measure `r.ν` on `H\G`. Following Mœglin–Waldspurger, vol. 1, §I.2.4,
p. 34, this function takes the value `ω(x) f(x⁻¹ j(p) x)` at `Hx` if `H ≤ ker ω`, and is
identically zero otherwise. Under these hypotheses,

`d_M · I^M(p, ω ∘ i, f_{M,ω}) = d_G · I^G(j(p), ω, f)`,

with `I = SimultaneousTransfer.orbital`. This is the identity
`I^{M̃}(γ, ω, f_{M̃,ω}) = I^{G̃}(γ, ω, f)` of Mœglin–Waldspurger p. 56 for
`γ ∈ M̃(F) ∩ G̃_reg(F)`, with a common Haar measure on `M_γ(F) = G_γ(F)`. Their orbital integrals
carry the normalizing factors `|D^{G̃}(γ)|^{1/2}` and `|D^{M̃}(γ)|^{1/2}`, written here `d_G` and
`d_M`, and `|D^{G̃}(γ)|^{1/2} = |D^{M̃}(γ)|^{1/2} δ_P(γ)^{1/2} a` is the hypothesis on them. The statement
has the same shape as `SimultaneousTransfer.ParabolicOrbitStatement`, which concerns
Schwartz–Bruhat functions and a locally constant modulus; here `f` is only continuous with compact
support and the modulus is `mulEquivHaarChar`.

If `ω` is nontrivial on `H`, then `ω ∘ i` is nontrivial on `A` because `e` maps `A` onto `H`
by `i`. Both weighted orbits are therefore zero by definition, as are their integrals.

Now suppose `H ≤ ker ω`. Then `A ≤ ker (ω ∘ i)` and the two weighted expressions descend to
the respective quotients. Write `g = i(m) u k` in the Iwasawa integration formula on `H\G`
with `Am ∈ A\M` and set `q = m⁻¹ p m`. Then `g⁻¹ j(p) g = k⁻¹ u⁻¹ j(q) u k` and
`u⁻¹ j(q) u = j(q) · commutator q u`. Since `ω` is trivial on `U`, `ω(g) = ω(i m) ω(k)`, and the
change of variable `v = commutator q u`, of Jacobian `a`, gives

`I^G(j(p), ω, f) = a⁻¹ ∫_{A\M} ω(i m) ∫_{U × K} ω(k) f(k⁻¹ j(q) v k) dv dk dm
 = a⁻¹ δ_P(p)^{-1/2} I^M(p, ω ∘ i, f_{M,ω})`,

using `δ_P(q) = δ_P(p)`. Multiplying by `d_G = d_M δ_P(p)^{1/2} a` gives the statement.

`ModulusStatement`. The modulus `y ↦ δ_P(y)` is continuous on `Y` (assumed locally compact) and
invariant under conjugation by `M`. Continuity: `y ↦ j(y)` is continuous, since it is the
restriction of the closed embedding `product` to `u = 1`; in the coordinates given by an orbit map
`G ≅ X`, which is a homeomorphism for a topological twisted space, `(y, u) ↦ ad(j y)(u)` and its
inverse are jointly continuous, and `Langlands.Haar.automorphismHaarModulusContinuity` applies.
Invariance: `j(m⁻¹ y m) = i(m)⁻¹ j(y) i(m)`, so `adU (m⁻¹ y m)` is the conjugate of `adU y` by
the automorphism `u ↦ i(m) u i(m)⁻¹` of `U`, and `mulEquivHaarChar` is multiplicative with
commutative values.

`ConstantTermConjugationStatement`. For `k₀ ∈ K`, the function `x ↦ ω(k₀) f(k₀⁻¹ x k₀)` (the
action `(x f)(m) = ω(x) f(x⁻¹ m x)` of Mœglin–Waldspurger p. 57) has the same constant term as
`f`. With `B.conj k₀ (B.conj k x) = B.conj (k k₀) x`, the integrand becomes
`ω(k k₀) f((k k₀)⁻¹ j(y) u (k k₀))`, and the right translation `k ↦ k k₀` preserves the Haar
measure of the compact group `K`. The factor `ω(k)` in the definition is the one for which this
holds; it is the sense in which the constant term has the right equivariance in `ω`.

`ConstantTermIndependenceStatement`. Let `P` and `Q` be two twisted Levi charts with the same
maps `i` and `j`, that is, the same Levi space, and possibly different radicals `U` and compact
subgroups `K`. At a point `p` assume the data of the orbital identity for both charts, with
Jacobians `a` for `P` and `b` for `Q` and `δ_P(p)^{1/2} a = δ_Q(p)^{1/2} b`. In particular,
`ω` is continuous and trivial on both radicals, and for the continuous compactly supported `f`
the common ambient `weightedOrbit` is integrable for the chosen quotient measure `r.ν` on `H\G`.
Then the constant terms for `P` and `Q` have the same orbital integral at `p`. Both sides equal
`δ_P(p)^{1/2} a · I^G(j(p), ω, f)` by the orbital identity with `d_M = 1`. For a regular
semisimple point of a reductive group, `δ_P(p)^{1/2} a = |D^G(p)|^{1/2} |D^M(p)|^{-1/2}` does not
depend on the parabolic.

This is the pointwise comparison behind the statement of Mœglin–Waldspurger, p. 56, that the
homomorphism `I(G̃(F), ω) → I(M̃(F), ω)` deduced from `f ↦ f_{M̃,ω}` does not depend on `K` and
`P̃`; the statement itself is only the equality of orbital integrals at a point `p` where both
charts carry the comparison data. The invariant quotient `I(M̃(F), ω)` (Mœglin–Waldspurger,
§I.2.4, p. 34) is the quotient of the test functions by those whose strongly regular orbital
integrals all vanish. Independence on that quotient needs, in addition, the comparison data at
every point of `M̃(F) ∩ G̃_reg(F)`, and the fact that orbital integrals at these points, regular
in `G̃`, already separate the classes in `I(M̃(F), ω)`. Neither is part of the statement; for
Schwartz–Bruhat functions over a nonarchimedean field of characteristic zero, this separation is
`Langlands.Endoscopy.SimultaneousTransfer.LeviSeparationStatement`. For abstract charts the
conclusion can fail at points without comparison data: with `G = S¹ × S¹`, `M` the first circle,
`K = G` and `U` either the second or the diagonal circle, the function `(z, w) ↦ z` has constant
terms `z` and `0`; there the commutator maps are constant and no Jacobian exists.

`ConstantTermStatement` is the conjunction of the six statements above.
