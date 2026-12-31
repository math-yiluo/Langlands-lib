# The edge of a norm under cochain transport

`CoeffComplex.Transport.onH0_norm` is a calculation with the differential
in `TotalZero` and the transport identities in `CochainTransport`. It
applies to two three-term complexes \(D,E\) acted on by a group \(\Gamma\)
with a topology. Write \(\alpha,\beta,\gamma\) for the actions in degrees
\(-2,-1,0\), and \(f,g\) for the differentials, with a prime for \(E\).

Let the homomorphism \(q:\Gamma\to G\) have a section \(s\), with \(G\) finite. For
\(z\in D^0\) suppose that \(V_\tau z\) and, for each \(\sigma\),
\(W_{\sigma,\tau}z\) depend on \(\tau\) only through \(q(\tau)\).
Assume the two edge maps are defined using homomorphisms \(i,j\)
with invariant images and that
\[
 i(x)=\prod_{t\in G}\gamma_{s(t)}z,\qquad
 j(y)=\prod_{t\in G}\gamma'_{s(t)}c(z).
\]
The transport sends the edge of \(x\) to the edge of \(y\).

Indeed, put
\[
 p_\sigma=\prod_t W_{\sigma,s(t)}z,\qquad b=\prod_t V_{s(t)}z.
\]
The function \(p\) is locally constant by local constancy of \(W\)
and finiteness of the product. In any product of a function factoring
through \(q\), replacing \(s(t)\) by \(\rho s(t)\) permutes the terms
by left multiplication by \(q(\rho)\). This is `shifted_product`.

Multiplying the identities `actW`, `actV` and `actC` over the section,
and using this permutation in the first two, gives
\[
\begin{aligned}
 \alpha'_\sigma(p_\rho)p_\sigma/p_{\sigma\rho}
     &= W_{\sigma,\rho}(i(x)),\\
 f'(p_\sigma)\beta'_\sigma(b^{-1})/b^{-1}
     &= V_\sigma(i(x)),\\
 g'(b^{-1}) &= c(i(x))/j(y).
\end{aligned}
\]
These are exactly the three components of the quotient of the transported
triple for \(x\) by the edge triple for \(y\). Thus that quotient is the
boundary of \((p,b^{-1})\), proving equality in \(H^0(E)\).
