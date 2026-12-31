# Toral stabilizers and central descent

`toralCentralDescent` proves `ToralCentralDescentStatement`. Write \(B\)
for the geometric torus image and \(r=y^{-1}q\theta^*(y)\).

## The toral stabilizer

`EndoscopicTorus.toral_stabilizer_mem_I` shows that if \(t,r\in B\) and
\(t^{-1}r\theta^*(t)=r\), then \(t\in I_r\). Commutativity gives
\(\theta^*(t)=t\). By `fixedTorusGeneration`, \(t\) differs by an
ambient central element from the image \(w\) of a point of the fixed
torus in the simply connected cover.

The projection of that torus is fixed by the twist by the lifting and
restriction identities. Its image in \(B\) commutes with \(r\), so its
geometric points belong to the full twisted centralizer. After base
change to the algebraic closure, reducedness of the source upgrades
this inclusion to a factorization through the full centralizer. The
source is connected, so the map factors through the identity component.
In particular \(w\in I_r\). Now \(tw^{-1}\) lies in the centre of
\(J_r=I_r\vee B\) and stabilizes \(r\), hence lies in \(I_r\) by
`specialCentre`. Multiplying back gives the assertion.

## Comparing the descent equations

For any special pair, `LPair.special_decomposition` factors each
cochain value as an element of the stable centralizer followed by an
element of the centre of the auxiliary group. The first factor fixes
the point, leaving a central conjugator in the descent equation. This
proves necessity by applying the argument to the target special pair.

Conversely, fix \(\sigma\). Take a central conjugator \(a\in Z(J_q)\)
by the preceding argument at the source and \(b\in Z(J_r)\) by the
assumed equation at the target. Write
\[
 x=y^{-1}ay,\qquad u=y^{-1}\sigma(y).
\]
Conjugation by \(y\) identifies \(I_r\) with \(I_q\). Thus \(x\) and
\(b\) centralize \(I_r\), which puts them in \(B\) by
`EndoscopicTorus.mem_range_of_centralizes_I`. Transporting the source
equation gives the target descent equation with conjugator \(xu\).
Cancelling the common central translation \(z_\sigma\) shows that
\(w=xub^{-1}\) stabilizes \(r\). By hypothesis \(u\in B\), so the
toral stabilizer argument gives \(w\in I_r\). As \(w=u(xb^{-1})\),
it induces the same conjugation as \(u\) on \(I_r\). Transporting back
shows that \(\sigma(y)y^{-1}\) acts by an inner automorphism on
\(I_q\). The conclusion follows from `specialToralTransport`.

`ToralCentralDescent.identifies_of_fixed` gives a direct sufficient
condition. If every \(u\) is fixed by the twist, it already stabilizes
\(r\), so one can use \(u\) itself in place of \(w\).
