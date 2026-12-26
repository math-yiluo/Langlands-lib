# Orbit measures from reductivity of the stable identity component: proof

`Langlands.Stabilization.TwistedElliptic.orbitMeasureReduction` proves the
unchanged `Langlands.Stabilization.TwistedElliptic.OrbitMeasureReductionStatement.{u}`
(module `Langlands.Stabilization.TwistedElliptic.OrbitMeasureReduction`) for
every universe `u`. Given the reductivity hypothesis `hred`, it applies
`orbitMeasureStatement_of_inputs` to `hred` and to
`adelicComponentCompact`, the proof of `AdelicComponentCompactStatement` in
the module `Langlands.Stabilization.TwistedElliptic.ComponentCompactProof`.
The auxiliary declarations lie in the namespace
`Langlands.Stabilization.TwistedElliptic.OrbitMeasureReductionProof`.

The argument is the standard one behind Labesse's use of quotient measures on
\(I(\mathbb A_F)\backslash G(\mathbb A_F)\) (Labesse 2004, §V.1). Quotient
measures exist and are unique when both groups are unimodular. Unimodularity of
\(I(\mathbb A_F)\) comes from that of \(I^\circ(\mathbb A_F)\) together with
compactness of \(I^\circ(\mathbb A_F)\backslash I(\mathbb A_F)\).

## General lemmas

Here \(F\) is a number field and adelic points carry the affine point
topology.

- `AdelicGroupPoints.isClosedEmbedding_map` shows that a closed immersion `i : I ⟶ G` of affine
  group schemes induces a closed embedding `I(𝔸_F) → G(𝔸_F)`. This is
  `isClosedEmbedding_affinePointsTarget`, once the adele ring is seen to be
  Hausdorff as a product of the infinite and the finite adeles.
- `eq_one_of_compact_leftQuotient`: let `φ : X →* ℝ≥0` be a continuous
  homomorphism that is trivial on a subgroup `N` whose coset space is
  compact. Then `φ` is trivial. It descends to the compact coset space, so
  its values are bounded. A value `φ y > 1` would give unbounded powers
  `φ (y ^ n)`, so `φ ≤ 1` everywhere. Then `φ x⁻¹ * φ x = 1` forces
  `φ x = 1`.
- For an embedding `I(𝔸_F) → G(𝔸_F)`, `AdelicGroupPoints.rangeEquiv` gives an
  isomorphism of topological groups onto the image `adelicImage i`.
- `hasOrbitMeasures_of_modularCharacter`: suppose `I(𝔸_F) → G(𝔸_F)` is a
  closed embedding and the modular characters of `I(𝔸_F)` and `G(𝔸_F)` are
  trivial. Then `HasOrbitMeasures i` holds. The image is a closed, locally
  compact, second countable subgroup. The pushed-forward Haar measure
  `onImage i m` is a regular Haar measure on it. Its modular character is
  trivial, by transport along `AdelicGroupPoints.rangeEquiv`
  (`modularCharacter_continuousMulEquiv`). So both Haar measures are right
  invariant (`isMulRightInvariant_of_modularCharacter_eq_one`).
  `compatibleMeasureExists` then gives a compatible quotient measure, and
  `IsCompatible.unique` gives its uniqueness.

## The identity component

- `adelicImage_identityComponentι_normal`: the image of `H°(𝔸_F)` in
  `H(𝔸_F)` is a normal subgroup. This comes from normality of the range of
  `H° → H` (`IdentityComponent.isNormal_range_identityComponentι`), evaluated
  on `𝔸_F`-points.
- `modularCharacter_eq_one_of_normal`: suppose `j : K ⟶ H` induces a closed
  embedding with normal image `N`, the modular character of `K(𝔸_F)` is
  trivial, and the coset space of `N` is compact. Then the modular character
  of `H(𝔸_F)` is trivial. On `N` it equals the modular character of `N`
  (`modularCharacter_normalSubgroup`). That character is trivial by transport
  from `K(𝔸_F)`. The modular character is continuous
  (`continuous_modularCharacter_of_locallyCompact`), so
  `eq_one_of_compact_leftQuotient` applies.

## Assembly

`orbitMeasureStatement_of_inputs` takes the reductivity hypothesis and the
compactness statement for smooth affine groups over number fields. It proves
`OrbitMeasureStatement`. Fix a quasi-semisimple rational twisted point and
let `I = stable hG θ p`. Then `I°` is smooth and affine.

1. `I°` is connected reductive by the hypothesis. So `I°(𝔸_F)` is unimodular
   (`AdelicGroupPoints.modularCharacter_eq_one_of_isConnectedReductive`).
2. The compactness statement, applied to `I`, gives `HasCompactOrbit
   (identityComponentι I)`. This is the third conjunct of the target.
3. `modularCharacter_eq_one_of_normal` makes `I(𝔸_F)` unimodular. Its
   inputs are the closed immersion `I° → I`, the normality lemma and steps 1
   and 2.
4. `G(𝔸_F)` is unimodular because `G` is connected reductive.
5. The inclusion `stableι hG θ p` is a closed immersion. This comes from the
   first conjunct, `IsClosedSubgroup (stableι hG θ p)`, of
   `stableCentralizer` from the module
   `Langlands.Stabilization.TwistedElliptic.StableCentralizerProof`.
   `hasOrbitMeasures_of_modularCharacter` with steps 3 and 4 gives the first
   conjunct. The same lemma for `I° → I`, with steps 1 and 3, gives the
   second.
