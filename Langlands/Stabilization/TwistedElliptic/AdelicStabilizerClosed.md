# Closedness of the adelic stabilizers in the connected model

`AdelicStabilizerClosedStatement` asserts that the stabilizers on which
[AdelicTransport](AdelicTransport.md) places its measures are closed.

Let \(F\) be a number field, \(\mathbb A=\mathbb A_F\) its adele ring and
\(\overline{\mathbb A}=\bar F\otimes_F\mathbb A\) the geometric adeles
(`GeomAdeles`). Let \(i:I\to G\) be a homomorphism of group schemes over
\(F\) whose source \(I\) is smooth and affine over \(F\). Let \(R\) be a
torus resolution of \(i\) (`TorusResolution`) and \(P\) an adelic pair over
\(R\) (`AdelicPair`). Thus \(P\) supplies a connected reductive enlargement
\(H\) and a connected reductive group \(A\) with a closed immersion
\(a:A\to H\) (the field `closedA`). A representative \(x\in
H(\overline{\mathbb A})\) of the connected model (`AdelicPair.Rep`)
satisfies \(x\sigma(x)^{-1}\in a(A(\overline{\mathbb A}))\) for every
\(\sigma\in\mathrm{Gal}(\bar F/F)\). The subgroup `AdelicPair.stab x`
of \(H(\mathbb A)\) consists of the \(g\) with
\[
  x\,g\,x^{-1}\in a\bigl(A(\overline{\mathbb A})\bigr),
\]
where \(g\) is viewed in \(H(\overline{\mathbb A})\) through
\(\mathbb A\to\overline{\mathbb A}\) (`Adelic.extend`). The coset condition
makes \(x^{-1}a(A)x\) Galois invariant. It descends to an inner form of
\(A_{\mathbb A}\) over the adele ring, with `AdelicPair.stab x` as its
group of \(\mathbb A\)-points. The statement says that this
subgroup is a closed subset of \(H(\mathbb A)\). Here \(H(\mathbb A)\)
(`AdelicGroupPoints F P.H`) carries its adelic topology, the topology
induced by the values of all regular functions
(`AdelicGroupPoints.topologicalSpace`).

## Relation to the transport statement

`AdelicTransportStatement` takes for \(i\) the inclusion `stableι hG θ p`
of the stable centralizer of a quasi-semisimple twisted rational point
\(p\). Its first conjunct is the present assertion for that \(i\). The
present statement quantifies over every \(i\) whose source is smooth and
affine, since the closedness uses only the closed immersion \(a\) and the
finite type of \(H\). It involves no measure and no Tamagawa
normalization. A closed subgroup of the locally compact group
\(H(\mathbb A)\) is itself locally compact and thus admits a left Haar
measure. Right invariance and the normalizations in `AdelicPair.IsTransport`
require further arguments.

## Provenance

This statement is derived. It is the first conjunct of
`AdelicTransportStatement`, stated for every adelic pair. As
[AdelicTransport](AdelicTransport.md) explains, the measures placed on
these stabilizers follow J.-P. Labesse, *Nombres de Tamagawa des groupes
réductifs quasi-connexes* (2001), §3.3, p. 428, where the measure of an
orbit is normalized by the measure of its stabilizer.

For closedness alone, finite type gives a finite extension \(E/F\) in
\(\bar F\) such that \(x\) comes from a point \(y\in H(B)\), where
\(B=\mathbb A\otimes_F E\). Conjugation by \(y^{-1}\) takes \(a(A_B)\)
to a closed subgroup of \(H_B\). Evaluating its defining equations on
\(g\in H(\mathbb A)\) gives continuous \(B\)-valued functions. Indeed, in
an \(F\)-basis of \(E\) each coordinate is a finite linear combination
over \(\mathbb A\) of values of regular functions on \(H\). Since
\(B\hookrightarrow\overline{\mathbb A}\) is injective, these equations
vanish exactly when \(xgx^{-1}\in a(A(\overline{\mathbb A}))\).
Their common zero set is closed because \(B\) is Hausdorff in these
coordinates. This argument needs no descent of the conjugate to \(E\).
