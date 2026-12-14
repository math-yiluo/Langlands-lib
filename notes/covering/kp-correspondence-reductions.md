# From the discrete metaplectic correspondence to segment heads, tempered representations and cuspidal lifts

The common local hypothesis is
[`KPMetaplecticCorrespondenceStatement`](../../Langlands/Covering/KazhdanPatterson/KPMetaplecticCorrespondenceStatement.md),
the essentially square-integrable correspondence of Flicker–Kazhdan §26
in the full-group form of Zou, Proposition 3.6. It fixes a linear and a
genuine central character related by \(\widetilde\omega(s(z^n))=\omega(z)\).
The table gives sufficient hypotheses for three deductions by composition
of the Lean implications below. The common local hypothesis is required
in each row.

| Conclusion | Additional hypotheses for this deduction |
| --- | --- |
| `KPSegmentHeadCorrespondenceStatement` | None |
| `KPTemperedCorrespondenceStatement` | None |
| `KPCuspidalGlobalCorrespondenceStatement` | `KPCuspidalSpectralComparisonStatement` |

Names starting with `KP` or `kp` are in `Langlands.KazhdanPatterson`.
The [source ledger](kazhdan-patterson-local-ledger.md) gives the hypotheses
of the individual correspondences.

## Two directions of local uniqueness

For the segment heads of Zou, Proposition 3.16, one needs uniqueness
of the **linear** lift. For the essentially tempered correspondence of
Proposition 3.20 one needs uniqueness on the **cover** at fixed genuine
central character. This distinction determines which premises survive.

1. Apply
   [`kpCuspidalLiftExponentReduction`](../../Langlands/Covering/KazhdanPatterson/KPCuspidalLiftExponentReduction.md)
   to the common hypothesis, `Langlands.AllFieldBZ.segmentHeadSquareIntegrable`
   and `kpHeadMaximalJacquetLift`. This gives `KPCuspidalLiftExponentStatement`,
   including the change of exponent under twisting.
2. [`kpSegmentHeadCorrespondence_of_inputs`](../../Langlands/Covering/KazhdanPatterson/KPSegmentHeadCorrespondenceReduction.md)
   uses the same three inputs, the exponent statement and `kpLinearLiftUniqueness`.
   In particular the exponent input can be derived before applying the
   segment-head implication.
3. Independently,
   [`kpTemperedCorrespondenceReduction`](../../Langlands/Covering/KazhdanPatterson/KPTemperedCorrespondenceReductionProof.md)
   uses the common hypothesis and `KPCoverLiftUniquenessStatement`.
   [`kpCoverLiftUniqueness`](../../Langlands/Covering/KazhdanPatterson/KPCoverLiftUniquenessProof.md)
   supplies the latter by applying `kpStarCharacterDetermination` to
   the character values at star lifts.
   Supply the other four inputs with `kpTemperedClassification`,
   `kpInducedProductLift`, `Langlands.Classification.localFieldSquareIntegrableProductTempered`
   and `Langlands.Classification.localFieldEssentiallyTemperedProductExponent`.
   Here two genuine representations with the same central character
   lifting to a single linear representation must be isomorphic.

## An irreducible witness in Mezo's setting

The finite-place formulation of [Mezo, Theorem 13.1 (iii)](../../Langlands/Covering/KazhdanPatterson/KPCuspidalGlobalCorrespondenceStatement.md)
assumes meticity at every finite place. An irreducible local component
can be a quotient of a metic representation. Passing meticity to that
quotient is what lets one apply a lifting theorem requiring a single
irreducible metic witness.

For a cuspidal realization with trivial split-centre action,
`kpCuspidalGenericComponent` supplies a generic component at a finite
place. The meticity hypothesis gives a surjection onto this component
by `IsCuspidalRealizationLocalComponent.metic_iff_quotient_presentation`.
For \(1<i\le r\), `KPMezoAssumptionOne` gives \(\gcd(n,i)=1\).
These coprimalities allow
[`kpGenericMeticQuotient`](../../Langlands/Covering/KazhdanPatterson/KPGenericMeticQuotientProof.md)
to transfer meticity along the surjection. This argument is implemented
in `irreducibleMetic_of_genericQuotient`.

The other two inputs to
[`kpCuspidalGlobalCorrespondence_of_genericQuotient`](../../Langlands/Covering/KazhdanPatterson/KPCuspidalGenericQuotientReduction.md)
can be supplied as follows.

* **Local lifting.**
  [`kpIrreducibleMeticLocalComponentLift_of_correspondence`](../../Langlands/Covering/KazhdanPatterson/KPMeticProductIrreducibilityReductionProof.md)
  gives `KPIrreducibleMeticLocalComponentLiftStatement` from the common
  local hypothesis alone. In the same module,
  `kpMeticProductIrreducibility_of_correspondence` derives the exponent
  and segment-head formulas above and applies `kpMeticProductIrreducibilityReduction`.
  Irreducibility of the linear product rules out linked linear segments.
  Weak linkage of the matching genuine segments would give linkage of
  those linear segments, so `kpUnlinkedProductIrreducibility` applies.
  This supplies `KPMeticProductIrreducibilityStatement` to
  [`kpIrreducibleMeticLocalComponentLiftReduction`](../../Langlands/Covering/KazhdanPatterson/KPIrreducibleMeticLocalComponentLiftReductionProof.md)
  alongside the correspondence on the blocks and `kpInducedProductLift`
  for the character relation of the product.
* **Trace identity.**
  [`kpCuspidalSpectralReduction`](../../Langlands/Covering/KazhdanPatterson/KPCuspidalSpectralReductionProof.md)
  takes `KPCuspidalSpectralComparisonStatement` and gives
  `KPCuspidalLiftedTraceIdentityStatement`. The
  [signed comparison](../../Langlands/Covering/KazhdanPatterson/KPCuspidalSpectralComparisonStatement.md)
  retains tests at infinity and eigencharacters outside the chosen finite
  set. The lifted trace identity includes a closed-span condition on
  competing discrete subspaces.

The conclusion compares lifts at finite places and gives uniqueness
up to unitary equivalence. The [fixed-centre formulation of §28](kp-global-lift.md)
has separate central-character and distinguished-place hypotheses.
