# Central descent for a transported torus point

`ToralCentralDescentStatement` is an internal criterion for the elliptic
representative clause of `EndoscopicPairStatement`. It combines the descent
equation of `LPair` with the inner action required by `LPair.Special`.

Work over a number field with a quasi-split chart and a twisted inner form
\(D\). Let \(q\) be the point of a `SpecialData` and \(B\) the geometric
image of an `EndoscopicTorus`. Suppose that \(y\) is a geometric point of
the ambient group with
\[
 r=y^{-1}q\theta^*(y)\in B,\qquad
 y^{-1}\sigma(y)\in B\quad\text{for every }\sigma.
\]
Then \(y\) identifies \(q\) with \(r\) in the sense of
`TwistedInnerForm.Identifies` if and only if for every \(\sigma\) there
exists \(b\in Z(J_r)\) with
\[
 \sigma(r)=z_\sigma\,b^{-1}r\theta^*(b).
\]
Here \(z_\sigma\) is `D.z σ`. The conjugators on the right can be
chosen separately for each Galois element. The condition imposes no
continuity or defect equation on these choices. Both the central subgroup
and the point in this test are on the target side of the transport.
