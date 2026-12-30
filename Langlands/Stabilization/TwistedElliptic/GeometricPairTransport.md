# Geometric comparison of two-term complexes of tori

This is an intermediate construction for Labesse's comparison of the
elliptic indices in Lemma IV.1.3 of *Stable twisted trace formula, elliptic
terms*. It uses the homotopy convention of `CochainTransport` and the
passage from geometric points to geometric adelic points of
`ToralCorrectionProof`.

Consider two complexes of tori $A\xrightarrow{f}B$ and
$A'\xrightarrow{g}B'$ in degrees $-2,-1$. The structure `PairLift` gives a
geometric isomorphism $(a,b)$ of these complexes and a locally constant
family $Z_\sigma:B\to A'$ over the algebraic closure satisfying

$$
 \sigma b(y)=b(\sigma y)\,g(Z_\sigma(\sigma y)).
$$

It also requires bounded exponent for the geometric kernel of $g$.
Applying this identity to $f(x)$ gives the analogous identity for $a$ after
composition with $g$. Comparing the identity at $\sigma\tau$ with its
iteration gives, after composition with $g$,

$$
 \sigma Z_\tau(\tau y)=Z_{\sigma\tau}(\sigma\tau y)/Z_\sigma(\sigma\tau y).
$$

In each case the quotient of the proposed two sides lies in the kernel of
$g$. For a common exponent $n>0$ of the kernel, choose an $n$th root of the
argument in the source torus and raise the equality modulo the kernel to
the $n$th power. This proves `first_defect` and `cocycle`.

Over a number field `onClasses` applies a geometric morphism to adelic
points modulo diagonal points. The three identities pass to these classes
by `action_atWide_of_geom`. The homotopy in `transport` is $U_\sigma(y) =
Z_\sigma(\sigma y)$ on classes. Its local constancy follows from local
constancy of the family and of the orbit of a representative. The third
coefficient is trivial, and the other homotopies are trivial.

Finally `comparison` uses this construction for the ambient and projected
pairs in `MovingPair`. Commutation on the terms and on the corrections is
required on geometric points. Each square then holds for the morphisms by
extensionality on tori, hence on adelic classes as well. Bijectivity of the
term maps comes from the geometric isomorphisms.
