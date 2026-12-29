# The relative logarithm of a regular centralizer

For a strongly regular rational point let \(Z\) denote the full twisted
centralizer and \(j:T=Z^\circ\to G\) the inclusion of its torus. Put
\(C=Z(\mathbb A)\cap G(\mathbb A)^1\) and \(\Delta=Z(F)\).
Write \(\mathfrak a_H=\operatorname{Hom}(X_F^*(H),\mathbb R)\) with its
pointwise topology. The space `centralizerParameter` is
\[
 V=\ker(\mathfrak a_T\longrightarrow\mathfrak a_G),
\]
where the arrow is dual to restriction along \(j\).

Given a positive power lift of exponent \(e\), `centralizerPower` provides
\(p:C\to T(\mathbb A)\) satisfying \(j(p(a))=a^e\). Define
\[
 \ell(a)=e^{-1}H_T(p(a))
\]
using the adelic logarithm `characterLog`. Naturality of the logarithm
places this vector in \(V\) since \(a^e\in G(\mathbb A)^1\).
`centralizerLog` is continuous, additive on products, and zero on
\(\Delta\) by rationality of \(p\) and the product formula.

For \(a=j(z)\in C\), injectivity of the torus inclusion gives
\(p(a)=z^e\). Thus `centralizerLog_of_map` recovers \(H_T(z)\). Applying
this identity to a power supplied by any other lift and dividing by the
positive exponent proves independence of the lift (`centralizerLog_eq`).

`centralizerLog_eq_zero_iff` identifies the kernel with `regularCompactPart`.
Indeed, if \(\ell(a)=0\), then \(p(a)\) belongs to \(T(\mathbb A)^1\).
Its image \(a^e\) belongs to the intrinsic kernel by the compact cover
of the torus modulo rational points. Every continuous real additive
character trivial on \(\Delta\) thus vanishes on \(a^e\) and hence on
\(a\). Conversely, evaluation of \(\ell\) at each rational character of
\(T\) is such a continuous additive character. Their simultaneous
vanishing forces \(\ell(a)=0\).
