# Galois action on pairs

The pair consists of a point \(X\) of the simply connected cover and
a point \(t\) of the torus. Conjugation by \(t\) lifts to an action
\(\tau_t\) on the cover using local lifts. The change
\(X\mapsto a^{-1}X\tau_t(a)\) is unchanged by central factors in
\(a\), so a lifted cochain with central defect gives a Galois action
after including the action on the scalar field.

## Conjugation over a test scheme

Write \(C\) for the simply connected cover, \(H\) for the quasi-split
group and \(\pi:C\to H\) for the map through the derived subgroup.
The construction of `conj` extends the local description of
`LiftedConjugation.Descent` to arbitrary test schemes. This lets us
apply it to the universal pair as well as to geometric adelic points.
For \(h\in H(A)\) and \(a\in C(A)\), `connectedLift` supplies an fppf
cover \(p:V\to A\) and \(k\in C(V)\) with \(p^*h\,\pi(k)^{-1}\)
central. On this cover set
\[
 p^*\tau_h(a)=k(p^*a)k^{-1}.
\]
The kernel of \(\pi\) is central since the derived subgroup embeds
in \(H\) and the covering isogeny is central. The independence lemma
for lifted conjugation therefore gives agreement on overlaps.
`CocycleTorsor.exists_desc` descends the conjugate to \(A\). Pulling
the cover back along any other local lift gives `conj_spec`, the
same formula for that lift.

The formula shows that conjugation commutes with pullback and
multiplication, fixes central elements and satisfies
\(\pi(\tau_h(a))=h\pi(a)h^{-1}\). On geometric adelic points the
cover and the formula together witness `AmbientConj`.

## The twisted action

For a torus coordinate \(s\), put \(h=R.t(s)\) and write
\(S_a(X)=a^{-1}X\tau_h(a)\). Then \(S_b(S_a(X))=S_{ab}(X)\)
and \(S_z\) is the identity for central \(z\). Moreover, if
\(u\pi(a)^{-1}\) is central in \(H\), `shift_proj` gives
\[
 \pi(S_a(X))h=u^{-1}(\pi(X)h)u.
\]
On \(C\times_F T\times_F\operatorname{Spec}\bar F\), `twist` sends
the covering coordinate to \(S_{U_\sigma}(X)\), keeps \(s\) fixed
and composes the coefficient projection with \(\operatorname{Spec}\sigma\).
Here \(U\) is a locally constant lift of the inner cochain \(u\)
modulo the center. Thus the pair component varies locally constantly.
Applying the twists for \(\sigma\) and then \(\tau\) uses the
product \(U_\sigma\,\sigma(U_\tau)\). Its ratio with
\(U_{\sigma\tau}\) is central by `isCentralPoint_defect`, proving
`twist_mul`. The defect at the identity also gives `twist_one`.
The section \((1,1)\) is equivariant because \(\tau_1\) is the
identity. Finally `twist_product` applies `shift_proj` to the
universal pair, giving precisely the conjugation needed to descend
the product through the inner chart.
