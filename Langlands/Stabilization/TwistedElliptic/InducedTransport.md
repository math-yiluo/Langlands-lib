# Homotopies of transports and transports induced by alignments

This module adds two things to the comparison of abelianized cohomology
through torus resolutions in `CochainTransport` and `RationalTransport`.
First, it defines a homotopy between two transports of three-term
complexes and proves that homotopic transports agree on degree-zero
classes. Second, it states two general assertions about the transports
that an alignment and a correction induce on the complexes of class groups.
Neither assertion assumes a rational or special setting, and the module
states them without proof.

## Homotopies (`CoeffComplex.Transport.Homotopy`)

Let \(D=[A\xrightarrow{f}B\xrightarrow{g}C]\) and \(E\) be complexes in
degrees \(-2,-1,0\) with an action of a topological group \(\Gamma\)
(`CoeffComplex`). A transport \(\varphi\colon D\to E\) (`CoeffComplex.Transport`)
is a chain map \((a,b,c)\). It is not equivariant: instead it comes with
homotopies \(U_\sigma\colon B\to A'\) and \(V_\sigma\colon C\to B'\) comparing
\(\sigma\circ\varphi\) with \(\varphi\circ\sigma\), and a second homotopy
\(W_{\sigma,\tau}\colon C\to A'\) for products. Here \(A',B',C'\) denote
the terms of \(E\).

A homotopy from \(\varphi\) to \(\psi\) consists of homomorphisms
\(H\colon B\to A'\) and \(K\colon C\to B'\) and a family
\(L_\sigma\colon C\to A'\), locally constant in \(\sigma\) at each point.
In additive notation, with \(\alpha,\beta,\gamma\) the actions on the terms
of \(D\) and \(E\), these satisfy

- \(\psi_a=\varphi_a+H f\), \(\psi_b=\varphi_b+f' H+K g\),
  \(\psi_c=\varphi_c+g' K\);
- \(\psi_{U,\sigma}=\varphi_{U,\sigma}+\alpha'_\sigma H-H\beta_\sigma+L_\sigma g\);
- \(\psi_{V,\sigma}=\varphi_{V,\sigma}+\beta'_\sigma K-K\gamma_\sigma-f' L_\sigma\);
- \(\psi_{W,\sigma,\tau}=\varphi_{W,\sigma,\tau}+L_{\sigma\tau}
  -\alpha'_\sigma L_\tau-L_\sigma\gamma_\tau\).

The first line says that \((H,K)\) is a chain homotopy between the
underlying chain maps. The other lines say how the homotopies \(U,V,W\)
change when the chain maps change by \((H,K)\) and by the degree-two
term \(L\).

`Homotopy.onH0_eq` proves that homotopic transports induce the same map
on degree-zero hypercohomology. Take a total cocycle \((x,y,z)\), so that
\(\gamma_\tau z=g(y_\tau)+z\) and
\(\beta_\sigma y_\tau+y_\sigma=f(x_{\sigma,\tau})+y_{\sigma\tau}\). The
corrected triples of `Transport.triples` for \(\psi\) and \(\varphi\) then
differ by the total boundary of the pair
\((\sigma\mapsto H(y_\sigma)-L_\sigma z,\;K z)\). This pair is admissible
because \(y\) and each \(\sigma\mapsto L_\sigma z\) are locally constant.
The Lean proof writes out the three coordinates of this identity and checks
each one in the additive group.

## Induced transports (`TorusResolution.InducedTransportStatement`)

Let \(R\) and \(S\) be torus resolutions (`TorusResolution`) of closed
subgroups \(i\colon I\to G\) and \(j\colon J\to H\) over a number field
\(F\), and let \(e\) be a map on geometric points. An alignment
(`TorusResolution.Alignment`) gives isomorphisms over \(\bar F\) of the
tori \(T\), \(S_{sc}\), \(T_{sc}\) and \(V\) of \(R\) and \(S\). These
isomorphisms are compatible with the structure maps and with \(e\) up to
conjugation by a geometric point of \(J\), but they are not Galois
equivariant. A correction (`Alignment.Correction`) writes their Galois
discrepancy on \(T\) through \(S_{sc}\) and \(V\), with a second-order term
\(W\). `Alignment.Induces` fixes all six maps of a transport of the
complexes of class groups \([S_{sc}\to T_{sc}\to V]\): \(a,b,c\) come from
the isomorphisms and \(U,V,W\) from the correction.

The statement asserts that such a transport exists for every alignment and
every correction. In other words, the prescribed maps are well defined on
classes and satisfy the identities of `CoeffComplex.Transport`. This is the
mechanism behind Labesse's remark in the proof of Lemma IV.2.1 (p. 513)
that abelianized cohomology is insensitive to inner twistings. The
abelianized cohomology of §IV.1 (pp. 509–510) is computed from the complex
\([S_{sc}\to T_{sc}\to V]\), and an inner twisting changes the
\(F\)-structures of these tori only by a discrepancy of the kind that a
correction records.

## Bijectivity (`TorusResolution.InducedBijectiveStatement`)

A transport induced by an alignment and a correction is bijective on
degree-zero classes (`CoeffComplex.Transport.onH0`). Its maps \(a,b,c\)
come from isomorphisms of tori over \(\bar F\), so they are bijective on
class groups. For a transport with bijective components, the corrected map
on triples is bijective, because it is triangular with \(a,b,c\) on the
diagonal. A triple is a continuous cocycle exactly when its image is one.
The map `Transport.lower` on pairs is bijective as well, and
`Transport.boundary` relates it to the boundaries. Hence boundaries
correspond to boundaries, and the map on \(H^0\) is bijective.
