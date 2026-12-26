# Descent and splitting at zero

Module `Langlands.TraceFormula.Ordinary.WeightedCharacter.LeviWeightsProof`
proves `LeviWeightsStatement` of [`LeviWeights`](LeviWeights.md), as
stated there, at every universe:

```lean
theorem leviWeights : LeviWeightsStatement.{u}
```

The statement is the value-at-zero form of J. Arthur, *An introduction to
the trace formula* (2005), §17, Lemmas 17.1, 17.5 and 17.6. The proof
starts from three theorems imported through
`Langlands.LinearAlgebra.GMFamiliesProof`: the smooth extension
`smoothExtension` (Lemma 17.1), and the alternate splitting identity
`alternateSplittingFormula` (Lemma 17.6) and descent identity
`descentFormula` (Lemma 17.5), which hold on complements of finitely
many hyperplanes. The sections and measures are those of these
identities throughout.

## The limit and its domain

For a smooth representative \(c'\), `smoothExtension` gives a smooth
function agreeing with the chamber sum on its regular domain. Its value
at zero gives a limit. This domain is dense since it contains the
parameters off all root walls, so `limUnder` equals any such limit.
Equality of the chamber germs passes to equality of the sums near zero.
This proves `LeviWeights.hasWeight_iff`.

For a face \(Q\), the chambers \(Q\cup S\) are chambers of the ambient
system and `isFamily_union` gives a smooth representative in the Levi
root system. This proves `face_limit`. In the central case all
restricted roots are zero, making the empty set a chamber. The identities
`cQM_empty` and `cQM_parabolic` identify the sum with that one chamber
function, so continuity gives `central`.

Both off-wall formulas can impose extra nonvanishing conditions
\(\Lambda(v)\ne 0\) for vectors in a finite set excluding zero. The
proof adjoins all nonzero restricted roots to this set. Evaluation at
each such vector defines a nonzero linear form on the dual, as witnessed
by the inner product with the vector. The common complement is dense by
`dense_nonzero_forms`. Since the smooth limit is already known to exist
on the regular domain, uniqueness on this smaller domain identifies it.

## The two identities

In `splitting`, multiply smooth representatives and use the alternate
splitting formula. Both selected faces are sign sets of points of the
Levi space. Off the root walls all denominators in both face sums are
nonzero. The face limits thus apply along the common domain, and taking
limits commutes with the finite sum and products.

In `descent`, first induce the smooth representative, using
`isFamily_inducedFamily`. For a zero determinant the summand is
identically zero. Otherwise `existsUnique_descentPoint` identifies the
intersection point and `descentSection_eq_posSet` its sign set.
Genericity makes the point regular. By
`FieldDescentRoots.theta_extendParam_ne_zero`, extension of a parameter
off the coarse root walls lands in the regular domain of the face sum.
The parameter extension is continuous linear, so composition gives the
required limit. Finite summation and the descent formula identify the
limit of the induced family.

Chamberwise multiplication preserves equality of germs. For induction,
the continuous parameter extension sends zero to zero, so the chosen
fine chambers also agree after substitution for parameters near zero.
These two observations transfer the identities to the original germs.

The statement and the modules it imports are unchanged. The theorem
depends on the axioms `propext`, `Classical.choice` and `Quot.sound`
only.
