# Component transport for the special index

The theorem `specialIndex` proves [`SpecialIndexStatement`](SpecialIndex.md)
by applying [`specialIndexReduction`](SpecialIndexReductionProof.md).
The reduction separates the comparison of relative class groups from the
three claims about geometric cosets.

For a special point $q$, write $I_q$ for its stable centralizer. A descended
component has a representative in the full geometric stabilizer of $q$,
and its coset modulo $I_q$ determines it. The subgroup $I_q$ has finite
index in the stabilizer, so the descended component set is finite.

Conjugation by an identification $y$ carries a representative $x$ to
$y^{-1}xy$. In composing the identifications, the two special pairs over
an intermediate point may differ. Their cochains agree modulo the stable
centralizer by the comparison of Labesse, *Stable twisted trace formula,
elliptic terms* (2004), Lemma III.4.4. This makes the map well defined on
descended components, with inverse given by $y^{-1}$. For a rational
prenorm witness $w$, the comparison instead sends $x$ to
$w\psi(x)w^{-1}$, where $\psi$ is the inner form isomorphism. The
translated cochain converts the boundary of $x$ into the descent condition
on this image, in both directions.

For $t\in I_q$, the [self-comparison](StableSelfTransport.md) uses a lift
of $t$ in the stable model to cancel conjugation by $t^{-1}$. This gives
an alignment with identity maps on tori and a zero correction inducing the
identity transport. The theorem [`innerCorrection`](InnerCorrectionProof.md)
supplies a correction for each alignment, and
[`TorusResolution.inducedTransport`](InducedTransportProof.md) supplies a
transport for each correction. By [`innerHomotopy`](InnerHomotopyProof.md),
each induced transport is homotopic to the identity transport. They therefore
all act as the identity on the full relative class group.
