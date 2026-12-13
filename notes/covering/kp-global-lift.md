# The centre and the meticity witness in the global metaplectic correspondence

The finite-place form of Flicker and Kazhdan, *Metaplectic correspondence*
(1986), §28, pp. 104–106, involves two choices that matter for using it with
other comparison theorems. Which genuine central character is prescribed? Which
representation passes the local block character test? The following declarations
are in `Langlands.KazhdanPatterson`. The table compares three propositions.

| Statement | Covered character in existence and uniqueness | Source of the local block test |
| --- | --- | --- |
| [`KPGlobalLiftStatement`](../../Langlands/Covering/KazhdanPatterson/KPGlobalLiftStatement.md) | The coefficient character `ε` | Any witnessing representation |
| [`KPFixedCentreGlobalLiftStatement`](../../Langlands/Covering/KazhdanPatterson/KPFixedCentreGlobalLiftStatement.md) | A compatible character `Ω` of the full centre | Any witnessing representation |
| [`KPFixedCentreIrreducibleMeticGlobalLiftStatement`](../../Langlands/Covering/KazhdanPatterson/KPFixedCentreIrreducibleMeticGlobalLiftStatement.md) | The same full central character convention | An irreducible witness at every finite place |

All three use three distinct finite places with essentially square-integrable
components, the first supercuspidal. The desired lift agrees at every finite
place. Uniqueness compares it with a discrete representation lifting at almost
all finite places and elliptic at the first two. The conclusion identifies
subspaces of a single quotient `L²`.

## Why the central character matters

The convention of pp. 53–54 and §18 fixes the character of the whole centre.
The ordinary idele class character `ω` comes from the cuspidal realization. The
compatible `Ω` is continuous, unitary, genuine for `ε`, trivial on the central
part of the automorphic subgroup, and agrees with `ω` at each normalized local
section evaluated at scalar `n`-th powers. The identity includes the infinite
places. The action on a subspace is the scalar action under right translation.

Zou, *Local metaplectic correspondence and applications* (2023), §3.1, Remark 3.1,
allows the local character identity (3.2) to be tested without first prescribing
the entire covered character. Compare the fixed character in Proposition 3.6.
The distinction has a precise consequence in
[`kpGlobalLiftCentreObstruction`](../../Langlands/Covering/KazhdanPatterson/KPGlobalLiftCentreObstruction.md).
Given the original input data, suppose there is a continuous unitary character
of the adelic cover trivial on the automorphic subgroup and the coefficient
group, nontrivial at some central element, and factoring at every finite place
through an ordinary character of open kernel and exponent dividing `n`.
Then `¬ KPGlobalLiftStatement`. Indeed, the projected star elements are `n`-th
powers, so the twist preserves the local tests. The asserted lift and its twist
would be the same subspace by unrestricted uniqueness, contradicting the change
of central action. The theorem assumes the input data and the character. It
supplies no arithmetic instance. The twist changes the sector in which the
fixed-centre statements test uniqueness.

## Which component passes the test?

Immediately before §27.3 on p. 103, Flicker and Kazhdan describe the relevant
representations as irreducible. `IsKPMeticRepresentation` tests the central
character on roots of unity for every essentially square-integrable inducing
block. `IsCuspidalRealizationLocalComponent` asks that intertwiner images span
the local restriction and that one map be nonzero. A surjective intertwiner
onto a witness allows precomposition without changing any of those images.

[`KPMeticComponentComparison`](../../Langlands/Covering/KazhdanPatterson/KPMeticComponentComparison.md)
proves that, given an irreducible component, `IsKPMeticLocalComponent` is equivalent
to the existence of a surjection from a representation passing the block test
onto that component. The strengthened premise requires one and the same witness
to realize the component, pass the block test and be irreducible. The lemma
`IsKPIrreducibleMeticLocalComponent.toMetic` forgets irreducibility. Applying the
[local existence statement](../../Langlands/Covering/KazhdanPatterson/KPIrreducibleMeticLocalComponentLiftStatement.md)
in the opposite direction requires first securing that stronger witness. Separate
irreducible witnesses at the three distinguished places alone do not provide this
at all finite places.

## Using trace comparisons and related global statements

* [`KPFixedCentreLocalTrace`](../../Langlands/Covering/KazhdanPatterson/KPFixedCentreLocalTrace.md)
  identifies the restricted `Ω` acting on irreducible local components. With
  the ordinary character identified locally, `finite_matching` specializes the
  central-average matching condition to this restriction. This verifies the
  choice of character in a local test.
  In comparing traces one also needs the ordinary scalar character of the
  supplied local component and invariance under changing representatives of
  the covered central average.
* [`KPTraceComparisonStatement`](../../Langlands/Covering/KazhdanPatterson/KPTraceComparisonStatement.md)
  prescribes irreducible ordinary sources with the indicated scalar characters
  at the test places. Its conclusion quantifies over a genuine spectral family
  with a nonzero scale factor. For the fixed-centre uniqueness argument one must
  still justify comparison in the specified sector, accounting for all eligible
  competitors, including their archimedean components, and control multiplicities.
  For example, repeating every summand twice and halving the scale preserves the
  displayed identity. The identity alone cannot count copies.
* [`KPFixedCentreTraceExtraction`](../../Langlands/Covering/KazhdanPatterson/KPFixedCentreTraceExtraction.md)
  gives a sufficient normalized identity with multiplicities and a closed span
  condition in the prescribed sector. The product character theorem forces a
  single summand. Irreducibility then identifies each competing subspace with it.
  In the argument on pp. 105–106, two comparisons can keep the supercuspidal
  place fixed and interchange the other two. If the first gives a lift away
  from the second place that is elliptic at the first and third, it qualifies
  as a competitor in the other comparison. Uniqueness there determines the
  missing component.
* A way to isolate `Ω` uses comparisons on **all central translates**. If
  each side is a summable expansion in unitary characters, subtract the
  expansions and divide by `Ω`. Translating by `z` multiplies each term
  of character `χ` by `χ(z) / Ω(z)`. Applying
  [`kpTraceCharacterProjection`](../../Langlands/Covering/KazhdanPatterson/KPTraceCharacterProjection.md)
  to the zero difference retains precisely the terms with `χ = Ω`. This
  explains why an identity at the neutral element alone leaves a gap.
  The coefficient on the source side must still be computed. Likewise a
  spanning family for competitors at the two auxiliary places need not
  coincide with the summands that survive a given pair of pseudo-coefficients.
* The Mezo formulation
  [`KPCuspidalGlobalCorrespondenceStatement`](../../Langlands/Covering/KazhdanPatterson/KPCuspidalGlobalCorrespondenceStatement.md)
  imposes `KPMezoAssumptionOne` and compares unitary equivalence classes. Its
  [lifted trace formulation](../../Langlands/Covering/KazhdanPatterson/KPCuspidalLiftedTraceIdentityStatement.md)
  explicitly requires containment of competing subspaces in a closed span.
  Both use `IsKPMeticLocalComponent`. To use the irreducible-witness formulation
  in that setting, justify the stronger local premise and the character data,
  and account for the difference in the distinguished-place hypotheses.
* [`KPRankTwoGlobalLiftExistenceStatement`](../../Langlands/Covering/KazhdanPatterson/KPRankTwoGlobalLiftExistenceStatement.md)
  also uses the existential local test and asks for existence without the three
  distinguished places. Specializing the rank in the three-place assertion
  retains its hypotheses.
