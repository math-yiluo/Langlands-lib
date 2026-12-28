# The homotopy on adelic classes of the common torus

The geometric identities in `FixedTateGeometry.common` must be evaluated on
adelic classes to compare the two arrows from first cohomology. This module
establishes those identities with the precise correction term used in
`CoeffComplex.Transport.triples`.

`onClasses` applies a geometric torus map $f$ to points over the geometric
adele algebra by `wideTransport`, and then passes to the quotient by diagonal
points. This is well defined by `diagonal_transport`, which identifies a
diagonal point with the constant point in the base-change chart. The map
respects composition, sends sums of morphisms to products of values, and for
base changes of rational maps agrees with `Adelic.classMap`. For the Galois
action one has
$$ \sigma(f_*x)=({}^\sigma f)_*(\sigma x). $$
Indeed `conjHom_point` gives precisely the hypothesis of
`action_wideTransport_of` in `InnerAction`. All these assertions are checked
on representatives before taking classes.

Let $p,q,k$ satisfy the two identities of `FixedTateGeometry.common`. Denote
by $P,Q$ the induced maps of classes for $j_I p,j_J q$ respectively, by $h$
the map `onClasses k`, and by $s_*$ the first differential of the target
complex. Let $\varphi$ be a cochain transport induced by the lift and
correction used to define $m$ and $a_\sigma$. The two conclusions are
$$
\begin{aligned}
\varphi.b(Px)&=Qx\;s_*(h x),\\
\sigma(h x)&=h(\sigma x)\;\varphi.U_\sigma(Px).
\end{aligned}
$$
For `first_identity`, apply the map on classes to $m p=j_J q+s k$, and
use `PreIndex.Lift.Induces` for the middle map. For `second_identity`, use
the Galois action formula and ${}^\sigma k=k+a_\sigma p$. Move the Galois
action through the rational maps $p,j_I$. The term through $B.Z_\sigma$
then agrees on representatives with the formula for $\varphi.U_\sigma$
in `Induces`.
