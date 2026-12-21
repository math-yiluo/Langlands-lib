# The obstruction class of a transporter

Labesse, *Stable twisted trace formula*, IV.2, pp. 513–514, passes from
\((x,u,a,\xi)\) to an abelianized companion, then to the bicomplex of
tori, and takes adelic-class coefficients. This module gives cochain
coordinates for that passage. It uses `AdelicPrenorm` for the connected
pair, `TorusResolution` for the three-term complex, and `TotalZero` for
the signs of the differentials.

Write \(H=G^*\), \(B=\bar F\otimes_F\mathbb A_F\), and \(\Gamma=\Gamma_F\).
Use \(\pi_G,\pi_I\) for the maps of the original simply connected covers
into \(H_1\), and \(\iota\) for the lift between the covers. In point
formulas we suppress diagonal embeddings, the inclusion \(j:H\to H_1\)
and the inclusions of tori.

## Factorizations and lifts

For fixed \(x\in H_1(B)\), `Factorization` asks for the three equalities
\[
 u_\sigma=\pi_G(U_\sigma) z_\sigma,\qquad x=\pi_G(X)t,\qquad
 a_\sigma=x u_\sigma\sigma(x)^{-1}=b_\sigma\pi_I(k_\sigma)s_\sigma .
\]
Here \(U,z,b\) are geometric cochains, \(z\) is central in \(H\), and
\(b\) is in \(Z_J\). This \(z\) accounts for the freedom to use an
\(H\)-valued inner twisting cochain. It is separate from the central
translation in the descent law of the twisted space. The factors
\(X,t,k,s\) use \(B\)-points of \(G^*_{\rm sc},T_1,I^*_{\rm sc},S_1\).
Set \(h_\sigma=b_\sigma s_\sigma z_\sigma^{-1}\).

In the two equations below, \({}^gY\) means the conjugation on a simply
connected cover induced by \(g\). `LiftedConjugation` specifies its value
by ordinary conjugation by a lift after an fppf cover of the test scheme.
The image of the lift may differ from \(g\) by a central element of
\(H_1\) in the ambient equation, or by an element centralizing \(I_1\)
in the stable equation.

## Coordinates in total degree zero

`StableEquation` and `AmbientEquation` require
\[
 k_\sigma\,{}^{s_\sigma}\sigma(k_\tau)\, d_{\sigma,\tau}=k_{\sigma\tau},
 \qquad X\,{}^tU_\sigma=\iota(k_\sigma)\,{}^{h_\sigma}\sigma(X)\, w_\sigma
\]
with \(d\) in \(S_{\rm sc}(B)\) and \(w\) in \(T_{\rm sc}(B)\).
The first measures the inverse defect of the stable factors. The second
compares the factors of \(x\pi_G(U_\sigma)=\pi_I(k_\sigma)h_\sigma\sigma(x)\).
These equations fix the sign convention. For example, projecting the
second to \(H_1\) gives \(\pi_G(w_\sigma)t=h_\sigma\sigma(t)\).
The factor \(s_\sigma\) disappears under \(v_1:T_1\to V\), and the
remaining geometric factors disappear in the adelic classes of \(V\).

`triple` takes the componentwise adelic classes of
\((d,w,v_1(t))\). `Represents` requires the two equations, locally constant
cochains and a total cocycle with the specified image in hypercohomology.
Thus the required identities in class coefficients are
\(\partial d=1\), \(\partial w=f(d)\), and
\(\partial v_1(t)=g(w)\), where \(f,g\) are the two maps of `R.tori`.

`TransporterClassStatement` states existence of factorizations and a
common unique represented class for every factorization of a fixed
transporter. It also requires all solutions of the two equations to be
locally constant and to produce cycles. This module states the result
without proving it.

`Obs` collects the represented classes as the transporter varies. `obs`
is the image of this **set** in \(E(I^*,H;\mathbb A_F/F)\), the cokernel
of the map from \(H^0_{\rm ab}(\mathbb A_F,H)\). The set formulation
retains the possibility of more than one class discussed on p. 514.
