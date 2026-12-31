# Transport to the adelic stabilizers

The theorem `adelicTransport` proves `AdelicTransportStatement` by applying
`adelicTransportReduction` from
[AdelicTransportReductionProof](AdelicTransportReductionProof.md)
to four results. The connected Tamagawa theorem fixes the
normalization. Existence from an arbitrary Haar measure then gives a
family with this normalization. The chain and tube ratio theorems ensure
that the normalization determines the entire family.

## Closedness and existence

Fix a resolution of the stable inclusion and an adelic pair \(P\). Write
\(a\colon A\hookrightarrow H\) for the enlarged inclusion. For a representative
\(x\), membership of \(g\in H(\mathbb A_F)\) in the stabilizer \(S_x\)
means that \(xgx^{-1}\) lies in the image of \(a\) on points over
\(\overline F\otimes_F\mathbb A_F\). The lemma `AdelicPair.isClosed_stab`
expresses this test by closed equations on \(H(\mathbb A_F)\).

Apply `connectedTamagawa` from [ConnectedTamagawaProof](ConnectedTamagawaProof.md)
to `P.connected`.
Its last conjunct gives a unique measure \(d a\) on \(A(\mathbb A_F)\)
satisfying `IsConnectedTamagawa`. The covolume condition makes it a
Haar measure.

The theorem `adelicTransportExists` in
[AdelicTransportExistsProof](AdelicTransportExistsProof.md)
takes \(d a\) as the prescribed base measure.
First, `AdelicPair.exists_sliceComparison` in
[AdelicTransportModel](AdelicTransportModel.md) chooses Haar measures on
the one-place subgroups that satisfy the trace comparison for every
closed matrix representation. Then `AdelicPair.transportsFrom_of_slices`
in [AdelicTransportGlobal](AdelicTransportGlobal.md) rescales the adelic
measures compatibly with these choices while fixing the measure at \(1\).
This gives a family \(m\) satisfying `P.TransportsFrom da m`.
The equivalence `AdelicPair.isTransport_iff` uses the Tamagawa condition
on \(d a\) to conclude `P.IsTransport m`.

## Why the family is unique

Consider a second family \(m'\). Uniqueness of \(d a\) gives equality of
the pushed measures at the representative \(1\). Since the subgroup is
closed, its inclusion is a measurable embedding. Equality of pushforwards
therefore implies equality on the subgroup.

An adelic translation of the coset carries each pushed measure to its
image by the same conjugation homeomorphism, so equality propagates in
both directions. For a change at a single place, suppose \(S_x\) and
\(S_y\) agree away from that place and \(m_x=m'_x\). Haar uniqueness
gives \(m'_y=c\,m_y\). Use the same closed matrix representation and the
same compact identity neighborhood in the common away subgroup for
both families. Their trace comparisons can use different charts.
On each of \(S_x\) and \(S_y\), `adelicTubeRatio` from
[AdelicTubeRatioProof](AdelicTubeRatioProof.md) compares the two charts.
In the ratio of tube volumes the common positive finite mass of the away
neighborhood cancels. The ratio of the remaining local volumes tends to
the ratio of the chart densities.

Multiplying these two changes of chart with the first
comparison gives the second density ratio, with the extra factor \(c\)
on the measure side. The density ratio is positive, so uniqueness of the
limit forces \(c=1\). This is the cancellation in
`TraceDensity.eq_one_of_agrees`.

The equality of away subgroups is symmetric. Hence the two families
agree at one end of a step if and only if they agree at the other.
The theorem `adelicChain` in [AdelicChainProof](AdelicChainProof.md)
joins \(1\) to each representative \(x\) by such steps. The image of the
adelic quotient map is open, so it contains a point agreeing with the
quotient value of \(x^{-1}\) outside finitely many places. This supplies
one adelic translate, after which the chain changes one place at a time.
Induction over `Relation.EqvGen` along this chain gives equality at every
representative. Function extensionality finishes the argument.
