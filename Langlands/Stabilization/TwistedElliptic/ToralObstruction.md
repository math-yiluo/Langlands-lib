# The obstruction to simultaneous toral correction

Let \(q\) be the point of special data over a number field \(F\), with
quasi-split chart \(L\) and twisted inner form \(D\). Write \(B\) for the
geometric points of the torus of an `EndoscopicTorus` \(Y\) in this chart
and \(i\) for `Y.incl`. Suppose \(d\) in the ambient geometric group satisfies
\[
 r=d^{-1}q\theta^*(d)\in i(B),\qquad d^{-1}\sigma(d)\in i(B)
 \quad\text{for every }\sigma\in\operatorname{Gal}(\bar F/F).
\]
Put \(S=i^{-1}(I_r)\) and \(C=i^{-1}(Z(J_r))\).

`ToralObstructionStatement` asserts that \(S\) and \(C\) are Galois stable.
It gives a locally constant cocycle \(u\) in \(B\) with
\(i(u_\sigma)=d^{-1}\sigma(d)\). For \(t\in B\), the transporter \(d\,i(t)\)
identifies \(q\) with its twisted conjugate in the sense of `D.Identifies`
if and only if
\[
 u_\sigma\,\sigma(t)t^{-1}\in SC\quad\text{for every }\sigma.
\]
In particular one such \(t\) exists if there is a surjective Galois-equivariant
group homomorphism from \(B\) to the geometric points of an induced \(F\)-torus
whose kernel lies in \(SC\).

This internal criterion for the elliptic representative clause of
`EndoscopicPairStatement` comes from the two factors in
`ToralIdentificationCriterionStatement`. It expresses the condition for
a single translation as triviality of the image of the cocycle in the
first Galois cohomology of \(B/SC\). The induced quotient is a sufficient
condition, with no assertion that such a quotient always exists.
