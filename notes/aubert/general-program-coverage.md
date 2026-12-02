# Coverage of general Aubert duality

This guide indexes the Lean results at Library commit
`ed928d2c6d0e541ed6e61d13d9de1593cd7d84ef`. The [declaration and dependency matrix](general-program-dependency-matrix.md)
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
| **2. Formal identities.** Theorem 1.7 and Corollary 1.10, pp. 2181–2183. | The rational and canonical Jacquet compatibility and cuspidal eigenvalue have exact proofs. Jacquet compatibility uses Aubert's longest representative, the associated standard Levi and actual conjugation. The rank-one length and Jacquet patterns have exact proofs. The general self-association bridge composes with the proof of Renard VII.1.3. The remaining Theorem 1.7 identities and both parts of Corollary 1.10 have reductions using general induced exact-K0 Weyl conjugacy. [Jacquet identity](../../Langlands/Representation/Aubert/General/RationalJacquetCompatibilityProof.md), [self-association bridge](../../Langlands/Representation/Aubert/General/RationalRankOneMaximalLeviBridge.md). |
| **3. Corrected module complex.** Aubert, pp. 2186–2187, erratum pp. 4687–4690, and Ban–Jantzen §4, pp. 160–162. | The Library constructs the actual terms, exterior-line signs, quotient-induced maps and terminal cokernel. It proves corrected Theorem 3.6 at full smooth `Alg({I})` scope, and the fixed- and associated-Levi terminal Jacquet comparisons, in rational and canonical forms. Degree counts removed roots. Exactness stops before the terminal degree `\|S\| - \|I\|`, where the quotient `E#` survives. The proof uses both-sided Bruhat supports, the length-prefix order and the actual induced transition maps on consecutive grades. [Corrected exactness](../../Langlands/Representation/Aubert/General/RationalCorrectedTheorem36Proof.md), [associated-Levi comparison](../../Langlands/Representation/Aubert/General/RationalAssociatedLeviComparisonProof.md). |
| **4. Finite-length and irreducible consequences.** Corollary 3.9, p. 2189, and erratum p. 4690. | The rational and canonical proofs give finite length of the actual `E#` for finite-length `E`, the identity `D_G[E] = (-1)^\|I\| [E#]` in the support category and full-smooth support retention. The class-formula propositions take witnesses for the exact class maps and the finite length of both objects. The reductions of nonzero irreducibility, irreducible cuspidal-series retention and actual double-Sharp isomorphism still use induced exact-K0 Weyl conjugacy on the available route. [Signed class formula](../../Langlands/Representation/Aubert/General/RationalSharpClassFormulaProof.md), [support retention](../../Langlands/Representation/Aubert/General/RationalSharpSupportRetentionProof.md). |
| **5. GL and the Zelevinsky comparison.** Definition 2.1, Remark 2.2 and Theorem 2.3, pp. 2184–2185. | The all-field rational-point operator realization proves the normalized functor and exact-K0 comparison at every rank, including zero, using matrix preservation. The p-adic `rationalTheorem23` proves the comparison with the earlier matrix operator and the segment formula with sign `(-1)^(n-k)`. Its whole-ring conclusion takes binary exactness, ring-law and polynomial-comparison witnesses. `rationalWholeGradedTheorem23Canonical` supplies all three witnesses for the whole-ring conclusion. Over arbitrary local fields the actual graded ring, support adjustment, unital multiplication and adjusted involutivity have proofs. The all-field segment exchange, integral span of segment monomials and whole-graded identification have exact proposition declarations. [Operator realization](../../Langlands/Representation/Aubert/General/LocalFieldGLRationalOperatorRealizationProof.md), [p-adic comparisons](../../Langlands/Representation/Aubert/General/GeneralLinearRationalTheorem23Proof.md), [all-field whole comparison statement](../../Langlands/Representation/Aubert/LocalFieldZelevinskyComparisonStatement.md). |

## Dependencies of the remaining proofs

For general reductive groups, the unresolved representation assertion on
these routes is `RationalInducedK0WeylConjugacyStatement`. Its published
reduction uses character independence to recover exact-K0 equality from
distribution characters. It takes ambient and Levi admissibility, both
proved, and generic same-Levi induction isomorphism. The latter reduces to
the generic irreducibility of the two inducing families. A proof of the Weyl proposition
provides the remaining input for the reductions of induction compatibility,
contragredient commutation, involutivity on exact K0, Corollary 1.10, Sharp
irreducibility, cuspidal-series retention and actual double-Sharp
involution. [Generic-isomorphism reduction](../../Langlands/Representation/Aubert/General/RationalInducedWeylGenericIsoReduction.md),
[declaration and dependency matrix](general-program-dependency-matrix.md).

In the all-field GL comparison, the segment exchange and segment-monomial
spanning propositions supply the remaining mathematical inputs to the
specified whole-ring identification. Spanning involves every finite product
of segment socle classes, including the empty product. The canonical
p-adic proof supplies the polynomial comparison through Zelevinsky's
multisegment socle exhaustion. The dependency account for the whole
all-field comparison follows its own proof. [GL source map](gl-specialization-source-map.md),
[all-field whole comparison statement](../../Langlands/Representation/Aubert/LocalFieldZelevinskyComparisonStatement.md).
