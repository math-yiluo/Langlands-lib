# Matching of twisted orbital integrals through an isomorphism of centralizers

All left quotients carry their Borel σ-algebras. For a group `G` with an endomorphism `θ` and
`δ ∈ G`, `twistedCentralizer θ δ` is the subgroup of `x` with `x⁻¹ δ θ(x) = δ`, and
`twistedOrbitalIntegral θ δ ν f` integrates `x ↦ f(x⁻¹ δ θ(x))` over the left quotient by this
subgroup against a quotient measure `ν` (the Library's `TwistedOrbital`).

## The relation

Let `G`, `G'` be topological groups with Borel σ-algebras, `θ`, `θ'` endomorphisms, `δ ∈ G`,
`δ' ∈ G'`, and `Ψ` an isomorphism of topological groups from the twisted centralizer of `δ` to
that of `δ'`. For ambient measures `μ`, `μ'` and functions `f`, `f'`, the proposition
`TwistedMatchingVia θ θ' δ δ' Ψ μ μ' f f'` says: for every right invariant Haar measure `μC` on
the twisted centralizer of `δ`, every right invariant measure `μC'` on that of `δ'` with
`Ψ_* μC = μC'`, and all quotient measures `ν`, `ν'` compatible with `(μ, μC)` and `(μ', μC')`
(`IsCompatible`), the two orbit functions are integrable and the twisted orbital integrals of
`f` at `δ` and of `f'` at `δ'` are equal.

It is the twisted form of the Library's `OrbitalMatchingVia` (module `MatchingOrbitalProduct`),
with the integrability of both orbit functions included. The relation is designed for the
regular case of base change, where one fixed isomorphism of the two centralizers is available.
For `GL_n` and a cyclic extension `E / F`, when `δ ∈ GL_n(E)` has a regular semisimple norm `γ`,
the twisted centralizer of `δ` and the centralizer of `γ` are isomorphic, and the measures on
the two centralizers are taken to correspond under this isomorphism. See Arthur–Clozel,
*Simple Algebras, Base Change, and the Advanced Theory of the Trace Formula* (1989), Chapter 1,
§3, printed p. 20, and Henniart–Lemaire, *Changement de base et induction automorphe pour GL_n
en caractéristique non nulle* (2011), §I.2.5, printed p. 17. For a norm that is not regular,
the twisted centralizer is in general only an inner form of the centralizer of the norm. It
need not be isomorphic to it, and associated measures are then defined through the inner-form
correspondence (Henniart–Lemaire, §I.2.5; Arthur–Clozel, Chapter 1, §1). `TwistedMatchingVia`
does not cover that case. The definition and the results below are internal to the Library and
are stated for abstract groups.

## Products

Let `D : G₁ × G₂ ≃ₜ* G` and `D' : G₁' × G₂' ≃ₜ* G'` be isomorphisms of topological groups
that intertwine `θ` with `(θ₁, θ₂)` and `θ'` with `(θ₁', θ₂')`. All six groups are locally
compact, Hausdorff and second countable, and the six twists are continuous.

- `productTwistedCentralizerEquiv D D' … Ψ₁ Ψ₂`: the isomorphism of twisted centralizers of `δ`
  and `δ'` assembled from isomorphisms `Ψ₁`, `Ψ₂` between the twisted centralizers of the
  components. It conjugates `Ψ₁ × Ψ₂` by the identifications `twistedCentralizerProductEquiv`
  of the twisted centralizers with the products of the component twisted centralizers.
  `productTwistedCentralizerEquiv_apply` gives its value `D' (Ψ₁ c₁, Ψ₂ c₂)` at `D (c₁, c₂)`.
- `twistedOrbitFunction_product_comp`: under the product chart
  `twistedOrbitProductHomeomorph` of the quotient, the orbit function of
  `x ↦ f₁(x₁) f₂(x₂)` is the product of the factor orbit functions.
- `map_productTwistedCentralizerEquiv`: for factor measures `m₁`, `m₂` with `m₂` s-finite, the
  product of the transported factor measures is the transport of the product measure
  (`Measure.map_prod_map`).
- `TwistedMatchingVia.prod`: if `f₁`, `f₁'` match through `Ψ₁` and `f₂`, `f₂'` match through
  `Ψ₂`, for right invariant Haar measures on the factors, and the two component twisted
  centralizers on the first side are commutative, then `x ↦ f₁(x₁) f₂(x₂)` and
  `x ↦ f₁'(x₁) f₂'(x₂)` match through the assembled isomorphism, for the images of the
  product measures under `D` and `D'`.

  Proof. It follows the proof of `OrbitalMatchingVia.prod`, with twists. Haar measures on the
  component centralizers are right invariant by commutativity. By uniqueness of right Haar
  measure (`exists_eq_smul_of_isMulRightInvariant`), the given measure on the twisted
  centralizer of `δ` is a multiple of their product, and the scalar is moved into the first
  factor. Compatible factor quotient measures exist (`compatibleMeasureExists`), and
  `twistedOrbitalProduct` gives a compatible product quotient measure with the product formula
  for orbital integrals. By `IsCompatible.unique` that measure is the given one. On the second
  side the images of the factor measures under `Ψ₁`, `Ψ₂` have the given measure as product
  (`map_productTwistedCentralizerEquiv`). The factor matchings give integrability and equality
  for each factor. Integrability of the products follows from `Integrable.mul_prod` and
  `twistedOrbitFunction_product_comp`, transported by the homeomorphism of quotients.
- `TwistedMatchingVia.pi`: for locally compact, Hausdorff, second countable groups `G i`,
  `G' i` indexed by `i : Fin (m + 1)`, with continuous twists `θ i`, `θ' i` acting componentwise
  as `piTwist θ`, `piTwist θ'`, matchings of `f i`, `f' i` through `Ψ i` for right invariant Haar
  measures `μ i`, `μ' i`, and commutative twisted centralizers on the first side, there is
  an isomorphism `Ψ'` of the twisted centralizers of `δ` and `δ'` in the products, acting on the
  `i`-th component by `Ψ i`, through which `x ↦ ∏ i, f i (x i)` and `x ↦ ∏ i, f' i (x i)` match
  for the product measures `Measure.pi μ`, `Measure.pi μ'`. The proof is by induction on `m`.
  For `m = 0` it transports along `finOnePiEquiv : (Π i : Fin 1, G i) ≃ₜ* G 0` with
  `measurePreserving_piUnique`. The step applies `TwistedMatchingVia.prod` to the Library's
  `finSuccPiEquiv`, with `finSuccPiEquiv_piTwist` and `map_finSuccPiEquiv_prod_pi`.

## Transport

- `TwistedMatchingVia.congr`: the relation depends on `Ψ`, `f`, `f'` only through their values.
- `pullbackTwistedCentralizerEquiv ψ ψ' … Ψ`: for isomorphisms of topological groups
  `ψ : G ≃ₜ* H` and `ψ' : G' ≃ₜ* H'` intertwining the twists, an isomorphism `Ψ` of the twisted
  centralizers of `ψ δ` and `ψ' δ'` pulled back to those of `δ` and `δ'` through the Library's
  `twistedCentralizerEquiv`. `pullbackTwistedCentralizerEquiv_apply` gives
  `ψ'(Ψ_pullback c) = Ψ(ψ c)`.
- `TwistedMatchingVia.of_equiv`: if `f` and `f'` match at `ψ δ` and `ψ' δ'` through `Ψ` for the
  image measures `ψ_* μ` and `ψ'_* μ'`, then `f ∘ ψ` and `f' ∘ ψ'` match at `δ` and `δ'` through
  the pulled back isomorphism for `μ` and `μ'`. Compatible measures are transported by
  `isCompatible_map_twistedOrbit`, and integrals and integrability by
  `integrable_and_twistedOrbitalIntegral_map_equiv`.
- `TwistedMatchingVia.of_twistedConj_right`: if `f` and `f'` match at `δ` and at the twisted
  conjugate `x⁻¹ δ' θ'(x)` through `Ψ`, and `μ'` is left invariant, then they match at `δ` and
  `δ'` through `Ψ` followed by the inverse of the conjugation `twistedCentralizerConj`. The
  quotient measure is transported by `isCompatible_twistedQuotientConj`, the integral by
  `twistedOrbitalIntegral_twistedQuotientConj`, and the orbit function satisfies
  `O_{x⁻¹ δ' θ'(x)}(x⁻¹ g) = O_{δ'}(g)`.
