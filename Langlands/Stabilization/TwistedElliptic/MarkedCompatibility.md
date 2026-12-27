# The total cocycle of two marked matrix data

This module derives a cochain comparison for the equivalence of pairs
in Kottwitz–Shelstad, *Foundations of twisted endoscopy*, §§2.1 and 7.1–7.2,
and Labesse, *Stable twisted trace formula: elliptic terms*, §IV.3.
It uses the matrix cocycle condition of `EndoscopicDatum` and the degree
convention of `Endoscopy.Principal.TorusComplex`.

For a homomorphism \(p:W\to\Gamma_F\) and a map \(f:R\to S\),
`TorusDual.weilComplex` gives \([\widehat S\to\widehat R]\) in degrees
zero and one. Its actions are contragredient via \(p\) and its regularity
condition requires continuity in every cocharacter coordinate. For
\(f=vr:T_{\rm sc}\to V\) in `MarkedComplex`, `relativePair` takes the
twist and Weil differences \(d,u\) to
\[
  (\alpha,\beta)=(i^*u,(r^*d)^{-1}).
\]

## Compatibility

Write \(s,t\) for the two twisted elements and \(g,h\) for lifts of
\(w\). Their commutators are the two central cocycle values \(a,c\).
For the aligning element \(x\), put \(D=xsx^{-1}t^{-1}\) and
\(U=xgx^{-1}h^{-1}\). Since \(x\) commutes with \(a\),
`compare_commutators` gives
\[
  D(tUt^{-1})c=aU(hDh^{-1}).
\]
Here \(D,U\) are the target full torus images of \(d,u(w)\).
The target marking identifies the two conjugations with the twist and
the Galois action. Both central elements lift to the full torus with
trivial restriction along \(r\). Injectivity of the torus embedding
and restriction therefore give
\[
  r^*d\,r^*(\theta^*u(w))=r^*u(w)\,{}^w(r^*d).
\]
Using \(v^*i^*u=u/(\theta^*u)\) gives
\(f^*\alpha(w)=\beta^{-1}{}^w\beta\), as proved in
`MatrixPairing.restrict_compatible`.

`relative_cycle` combines this equation with the crossed homomorphism
law of `restrict_cocycle` under the explicit coordinate continuity
hypothesis. `sectionMatch_iff_total` rewrites both equations of
`isBoundary_iff` as equality of the relative pair with
\((w\mapsto y^{-1}{}^wy,f^*y)\) for one \(y\in\widehat V\).
The equivalence with this boundary test holds without a continuity
hypothesis. The comparison with adelic characters requires further
arithmetic input.
