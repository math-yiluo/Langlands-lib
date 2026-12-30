# Transport on edge classes represented by norms

This is a cochain criterion for the topology in the comparison of
Labesse, *Stable twisted trace formula, elliptic terms*, IV.2.1. It
follows from the transport equations of `CochainTransport` and the
boundary convention of `TotalZero`.

For a transport \(\varphi:D\to E\), `NormEdge` relates a pair of classes
represented by edge cycles \((1,1,X)\) and \((1,1,Y)\). It requires a
finite family \(s_i\) in the acting group and a point \(z\in D.C\) with
\[
 X=\prod_i \gamma_D(s_i)z,\qquad
 Y=\prod_i \gamma_E(s_i)c(z).
\]
Left multiplication of the \(s_i\) by any group element must permute
the values \(V_{s_i}z\) and \(W_{\tau,s_i}z\) simultaneously for all
\(\tau\). This condition holds for representatives of a finite quotient
when the evaluations factor through that quotient in the indicated
argument. No normalization of the corrections at the identity is needed.

`NormEdge.onH0` checks the boundary explicitly. Put
\[
 v=\prod_i V_{s_i}z,\qquad u_\sigma=\left(\prod_i W_{\sigma,s_i}z\right)^{-1}.
\]
Local constancy of \(u\) follows from that of \(W\) by taking finite
products and inverses. Multiply the `actW` identities over the family
and reindex the factors involving \(\tau s_i\) to obtain
\(\partial u(\sigma,\tau)=(W_{\sigma,\tau}X)^{-1}\).
The `actV` identities similarly give
\(f_E(u_\sigma)\beta_E(\sigma)v/v=(V_\sigma X)^{-1}\).
Finally `actC` gives \(g_E(v)=c(X)^{-1}Y\). Together these say the
boundary of \((u,v)\) is the quotient of the target edge cycle by the
transported source cycle.

`continuous_open_of_normEdge` applies to a space with a chosen point and
two continuous open maps to the cohomology groups that send the point
to the identities. If every pair of values satisfies `NormEdge`, the
transport carries the first map to the second. Each map sends the
neighborhood filter of the chosen point onto the identity neighborhood
filter in its target. Thus the transport on cohomology is continuous
and open. The criterion assumes the two parametrizations are given.
