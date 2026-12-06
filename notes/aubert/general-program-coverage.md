# Coverage of general Aubert duality

This guide indexes the Lean results at Library commit
`add3df439886fbb095971fcab7846770edf09252`. The [declaration and dependency matrix](general-program-dependency-matrix.md)
names the exact propositions, proof terms and inputs. The
[corrected source map](general-program-source-map.md) records the source
locators and the repairs to the arguments.

## General scope

The general constructions and propositions use actual rational points of
connected reductive groups, complex smooth representations and an arbitrary
nonarchimedean local field. They include either characteristic, nonsplit and
non-quasisplit groups, and relative rank zero. For the actual maximal split
torus `T₀`, the relative Weyl group and its standard-Levi subgroups have the
full centralizer in the denominator. The empty standard Levi is that
centralizer. The rational statements display their structural and functor
premises. The canonical statements use the Library's canonical geometry and
topology. Where the canonical operator takes proof arguments for induction
and Jacquet finite length, both propositions have published witnesses.
[Chapter V structural boundary](../renard/chapter-v-structural-inputs.md),
[rational formal targets](rational-formal-target-map.md).

## The five result families

| Source family | Library coverage |
| --- | --- |
| **1. Actual exact group and operator.** Aubert, Definition 1.5, p. 2181. | The exact group has the relations from every short exact sequence of actual smooth finite-length modules. The ambient and standard-Levi constructions use the actual normalized induction, Jacquet, conjugation and smooth-dual maps. The operator is `∑ J, (-1)^\|J\| i_J r_J`. Exact proofs of the ambient and Levi admissibility and contragredient-length propositions support the dual map. [Rational operator](../../Langlands/Representation/Aubert/General/RationalAlternatingOperator.md), [canonical operator](../../Langlands/Representation/Aubert/General/CanonicalRationalOperator.md). |
| **2. Formal identities.** Theorem 1.7 and Corollary 1.10, pp. 2181–2183. | Exact rational proofs give induced exact-K0 Weyl conjugacy, all five assertions of Theorem 1.7 and both parts of Corollary 1.10: contragredient commutation, induction and Jacquet compatibility, involutivity, the cuspidal eigenvalue, and Corollary 1.10(a) and (b). Jacquet compatibility uses Aubert's longest representative, the associated standard Levi and actual conjugation. Involutivity applies the signed-sum reduction to induction compatibility, which the proof derives from the geometric expansion and Weyl conjugacy. For Corollary 1.10(b), `rationalRankOneJacquetModules` supplies both the length-two constituent sequence and its Jacquet pattern. The exchange uses those data, rank-one self-association and induced Weyl conjugacy. The canonical endpoints use the corresponding proofs and rational-to-canonical bridges. [Weyl conjugacy](../../Langlands/Representation/Aubert/General/RationalInducedWeylConjugacyProof.md), [contragredient commutation](../../Langlands/Representation/Aubert/General/RationalContragredientCommutationProof.md), [induction identity](../../Langlands/Representation/Aubert/General/RationalInductionCompatibilityProof.md), [Jacquet identity](../../Langlands/Representation/Aubert/General/RationalJacquetCompatibilityProof.md), [involutivity](../../Langlands/Representation/Aubert/General/RationalInvolutivityProof.md), [Corollary 1.10(b)](../../Langlands/Representation/Aubert/General/RationalCorollary110bProof.md), [rank-one Jacquet proof](../../Langlands/Representation/Aubert/General/RationalRankOneJacquetModulesProof.md), [rank-one self-association](../../Langlands/Representation/Aubert/General/RationalRankOneSelfAssociationProof.md). |
| **3. Corrected module complex.** Aubert, pp. 2186–2187, erratum pp. 4687–4690, and Ban–Jantzen §4, pp. 160–162. | The Library constructs the actual terms, exterior-line signs, quotient-induced maps and terminal cokernel. It proves corrected Theorem 3.6 at full smooth `Alg({I})` scope, and the fixed- and associated-Levi terminal Jacquet comparisons, in rational and canonical forms. Degree counts removed roots. Exactness stops before the terminal degree `\|S\| - \|I\|`, where the quotient `E#` survives. The proof uses both-sided Bruhat supports, the length-prefix order and the actual induced transition maps on consecutive grades. [Corrected exactness](../../Langlands/Representation/Aubert/General/RationalCorrectedTheorem36Proof.md), [associated-Levi comparison](../../Langlands/Representation/Aubert/General/RationalAssociatedLeviComparisonProof.md). |
| **4. Finite-length and irreducible consequences.** Corollary 3.9, p. 2189, and erratum p. 4690. | The rational and canonical proofs give finite length of the actual `E#` for finite-length `E`, the identity `D_G[E] = (-1)^\|I\| [E#]` in the support category and full-smooth support retention. The class-formula propositions take witnesses for the exact class maps and the finite length of both objects. Exact rational proofs give nonzero irreducibility of `E#` and the actual isomorphism `(E#)# ≃ E`. An exact rational proof derives retention in the irreducible cuspidal series from the support-retention and irreducibility theorems. The canonical versions follow through the Library's bridges. [Signed class formula](../../Langlands/Representation/Aubert/General/RationalSharpClassFormulaProof.md), [Sharp irreducibility](../../Langlands/Representation/Aubert/General/RationalSharpIrreducibleProof.md), [cuspidal series](../../Langlands/Representation/Aubert/General/RationalSharpCuspidalSeriesProof.md), [Sharp involution](../../Langlands/Representation/Aubert/General/RationalSharpInvolutionProof.md). |
| **5. GL and the Zelevinsky comparison.** Definition 2.1, Remark 2.2 and Theorem 2.3, pp. 2184–2185. | The all-field rational-point operator realization proves the normalized functor and exact-K0 comparison at every rank, including zero, using matrix preservation. Over arbitrary local fields the actual graded ring, unital multiplication, adjusted involutivity and exchange of the actual segment socle and special head have proofs. The unadjusted exchange carries `(-1)^(n-k)`. Over every nonarchimedean local field, `localFieldSegmentMonomialSpanning` proves that the segment socle monomials span the graded exact group over `ℤ`. `localFieldZelevinskyComparison` proves that the adjusted operator is the unique unital multiplicative endomorphism of the whole graded group with Zelevinsky's segment assignment, and that it is an involution. At p-adic scope, `rationalTheorem23` compares the two operators and gives the segment formula, and `rationalWholeGradedTheorem23Canonical` proves the whole-ring conclusion at the proved witnesses. [Operator realization](../../Langlands/Representation/Aubert/General/LocalFieldGLRationalOperatorRealizationProof.md), [all-field segment exchange](../../Langlands/Representation/Aubert/LocalFieldSegmentExchangeProof.md), [all-field spanning](../../Langlands/Representation/Aubert/LocalFieldSegmentMonomialSpanningProof.md), [all-field whole comparison](../../Langlands/Representation/Aubert/LocalFieldZelevinskyComparisonProof.md), [p-adic comparisons](../../Langlands/Representation/Aubert/General/GeneralLinearRationalTheorem23Proof.md). |

## Proof dependencies and the whole-graded comparison

The general Weyl proof compares induced twists on a common principal open
and uses continuity and character independence to recover the exact-K0
equality. Induction compatibility, contragredient commutation, K0
involutivity, Corollary 1.10(b) and the irreducible Sharp consequences use
this branch. Corollary 1.10(a) uses the association of supercuspidal
inductions in Renard VI.5.4. The matrix gives the exact applications and
the representation-theoretic dependencies of each route. [Weyl conjugacy proof](../../Langlands/Representation/Aubert/General/RationalInducedWeylConjugacyProof.md),
[dependency matrix](general-program-dependency-matrix.md).

Over every nonarchimedean local field,
`Langlands.Aubert.LocalFieldGraded.localFieldZelevinskyComparison` proves
the whole-graded identification. Any two endomorphisms with the unit,
product and segment values agree on every finite product of segment socle
classes, including the empty product. These products span the group by
`localFieldSegmentMonomialSpanning`. The adjusted operator has these values
by its unital multiplicativity and the proved segment exchange, and
`Langlands.AllFieldBZ.Classification.segmentHeadExistence` supplies the
actual heads. Spanning follows from the multiplicity-one triangularity
`localFieldSegmentMonomialTriangularity` (Zelevinsky, Theorem 7.1 and
Corollary 7.5). Its proof uses successive highest derivatives and
multisegment socle exhaustion. The canonical p-adic proof supplies the
polynomial comparison through Zelevinsky's multisegment socle exhaustion.
[GL source map](gl-specialization-source-map.md),
[all-field whole comparison](../../Langlands/Representation/Aubert/LocalFieldZelevinskyComparisonProof.md),
[triangularity](../../Langlands/Representation/Aubert/LocalFieldSegmentMonomialTriangularityProof.md).

Over every nonarchimedean local field,
`Langlands.AllFieldBZ.Classification.orderedSegmentProductSocle` proves
Zelevinsky's Theorem 6.1(a). A precedence-ordered normalized product of
segment socles contains an irreducible subrepresentation, and every
irreducible embedding has the same image. In rank zero the empty product
is the scalar line. In the same namespace, `multisegmentSocleExhaustion`
proves Theorem 6.1(c): every irreducible smooth representation is the strong
socle of such a product of segment socles of total degree its rank.
`unlinkedSegmentSocleProductIrreducible` proves the sufficient direction of
Theorem 4.2, irreducibility of the product of pairwise unlinked segment
socles. `linkedSegmentSocleReverseProductStructure` proves Proposition 4.6
for two linked segments whose second precedes the first. The reverse product
has a unique irreducible subrepresentation, inequivalent to its irreducible
quotient, the product of the union and intersection socles (an empty
intersection omitted).
[Ordered socle proof](../../Langlands/AllFieldBZ/Representation/Classification/OrderedSegmentProductSocleProof.md),
[exhaustion proof](../../Langlands/AllFieldBZ/Representation/Classification/MultisegmentSocleExhaustionProof.md),
[unlinked products](../../Langlands/AllFieldBZ/Representation/Classification/UnlinkedSegmentSocleProductIrreducibleProof.md),
[linked reverse product](../../Langlands/AllFieldBZ/Representation/Classification/LinkedSegmentSocleReverseProductStructureProof.md).
