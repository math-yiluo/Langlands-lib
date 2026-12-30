# A normal embedding into the enlarged inner group

The construction uses the descent identities for `TwistedInnerForm` and
`Enlargement.Inner`. Let \(e:B_{\bar F}\simeq H_{\bar F}\) be the inner
isomorphism of the enlargement, \(\psi\) the original inner isomorphism,
\(j\) the embedding into \(H\), and \(r=j(D.\mathrm{origin})\).

The composite \(e^{-1}j\psi\) commutes with the Galois action on geometric
points because the two inner actions are given by the same cochain.
`DiagramQuotientDescentProof.exists_hom_of_equivariant` descends it to
\(j':G\to B\). Closed immersion descends along the field extension. The
image of \(j\) is normal by `Enlargement.twistedConjugate_mem_range`. On
each test scheme divide the twisted conjugate of \(j(g)\) by the twisted
conjugate of \(1\), both by \(x^{-1}\), to obtain \(xj(g)x^{-1}\). Base change,
transport along \(e\), and reflection of normality give normality of the
image of \(j'\).

Transport the enlarged twist \(\theta_H\) to the automorphism
\(e^{-1}\operatorname{Int}(r)\theta_H e\). In its Galois conjugate the
extra factor from `TwistedInnerForm.action_origin` is the image of a
central point. It commutes with every geometric point by
`Enlargement.commute_onPoints_j` and cancels in conjugation. The same
descent argument gives a homomorphism \(\varphi\) over \(F\), which is an
isomorphism since it becomes one after base change. The chart compatibility
identity and functoriality of inner automorphisms give
\(\varphi j'=j'\theta\) after the faithful extension. These data form
`Inner.Model`.

On geometric adelic points the embedding and twist identities hold by
functoriality of `wideTransport`. If \(a\) has endpoint \(\delta\), write its
transporter equation using \(e(j'(\delta))r\) for the chart coordinate in
\(H\). Compare with the equation for the representative multiplied on the
right by \(e(g)\). Cancelling the original transporter and using the twist
identity yields
\[
 j'(\delta_{a g})=g^{-1}j'(\delta)\varphi(g).
\]
Injectivity of extension to geometric adeles and of \(e\) gives this
identity on ordinary adelic points.
