# Simultaneous correction of toral discrepancies

`toralObstruction` proves `ToralObstructionStatement`. Write \(q\) for the
special point, \(d\) for its transporter and \(r=d^{-1}q\theta^*(d)\).
Write \(i:B\to G^*(\bar F)\) for the torus inclusion on geometric points.

## The two stable subgroups

Since \(d^{-1}\sigma(d)\) belongs to \(i(B)\), it commutes with \(i(\sigma t)\)
for every \(t\in B\). Thus \(j(t)=d\,i(t)d^{-1}\) is Galois equivariant
(`ToralObstruction.conj_smul`). By `PrenormTransport.I_conj`, the preimage
\(S=i^{-1}(I_r)\) equals \(j^{-1}(I_q)\). The given stable model of \(I_q\)
makes this preimage Galois stable.

The preimage \(C=i^{-1}(Z(J_r))\) consists exactly of the elements whose
image under \(j\) commutes with \(I_q\) (`ToralObstruction.center_iff`).
Indeed, \(I_r\subset J_r\), and conversely an element of \(i(B)\) centralizing
\(I_r\) belongs to \(J_r=I_r\vee i(B)\) and hence to its centre by
`specialCentre`. Transport the commutation equation by \(d\).
Galois stability follows by applying \(\sigma\) to this equation with
the test element replaced by its \(\sigma^{-1}\)-translate.

## The cocycle and its correction

Lift \(d^{-1}\sigma(d)\) to \(u_\sigma\in B\).
Injectivity of \(i\) transfers local constancy and the cocycle identity
to this lift (`ToralObstruction.lift`). For a translation \(t\in B\),
set \(x=u_\sigma\,\sigma(t)t^{-1}\). The factorization tested by
`toralIdentificationCriterion` asks for \(s\in S\) with
\(i(s)^{-1}i(x)\in Z(J_r)\). This is precisely \(x\in S\vee C\) by the
description of a subgroup join in a commutative group.

Finally suppose \(p\) maps \(B\) equivariantly onto the geometric points of
an induced torus, with \(\ker p\subset S\vee C\). Apply
`Geometric.Descent.induced_coboundary` to \(p(u_\sigma)\). It gives one
\(z\) with \(p(u_\sigma)=z\,\sigma(z)^{-1}\) for all \(\sigma\).
Lift \(z\) to \(t\in B\). Then \(p(x)=1\) for every \(\sigma\), so the
same \(t\) satisfies all of the identification conditions.
