# The unipotent integral in the Levi centralizer

In §6, p. 250 of *The local behaviour of weighted orbital integrals*,
Arthur identifies the first integration after the triple integral
following (6.1) with an invariant integral over the unipotent conjugacy
class. `ArthurUnipotentStatement` gives the finiteness and transformation
properties of that integration, retaining the character of the twisted
formula in Mœglin–Waldspurger, *Stabilisation de la formule des traces
tordue*, vol. 1, II.1.2, pp. 185–186.

Take `ArthurData` with `HasAdjointWeights` over a nonarchimedean local
field of characteristic zero (`F : Type`), with affine groups locally of
finite type and affine structure maps. Given Jordan data \(p=us\) and a
centralizer model for \(p\) in the Levi, write \(u_0\) for the image of
\(u\) in \(G(F)\). Write \(Z,H\) for the images of the rational points
of the neutral Levi centralizers of \(p,s\), respectively. Take the
inclusion \(Z\le H\), a Haar measure on \(G(F)\) and compatible orbit
data on \(Z\backslash G(F)\). Take a Haar measure on \(H\) and compatible
orbit data on \(Z\backslash H\), with the same measure on \(Z\) under
the subgroup identification. Let \(dv\) denote this last quotient
measure.

For any Borel section \(A\) of \(H\to Z\backslash H\), the map
\(U(v)=A(v)^{-1}u_0A(v)\) satisfies \(U(Zh)=h^{-1}u_0h\). Its inverse
image of every compact subset of \(G(F)\) has finite measure. For a
continuous complex character \(\omega\), a Schwartz–Bruhat test \(f\)
on \(G(F)\), and \(r,s'\in G(F)\), put
\[
 V_{r,s'}(v)=\omega(A(v))f(rU(v)s'),\qquad
 I(r,s')=\int_{Z\backslash H} V_{r,s'}(v)\,dv
\]
if \(\omega\) kills \(Z\), and set the integrand and integral to zero
otherwise. The integrand at \(Zh\) is given by the same rule with \(h\)
in place of \(A(v)\). It is absolutely integrable for every \(r,s'\).
The function \(I\) is locally constant on \(G(F)\times G(F)\), and
\[
 \omega(h) I(rh^{-1},hs')=I(r,s')\qquad(h\in H).
\]
These translations encompass the entire inner integral of
`ArthurDescentStatement`. For its representatives \(x,y\), take
\(r=y^{-1}x^{-1}i(X.\mathrm{cen}(t))\) and \(s'=xj(s)\theta(y)\).

To see the source of the finiteness assertion, choose a single perturbation
in general position with neutral centralizer \(Z\) in the ambient group.
On \(H\), the twisted orbit of this perturbation differs from the
unipotent orbit by fixed left and right factors. Thickening by a compact
identity neighbourhood preserves compact bounds on the orbit. Restricting
the resulting subgroup average to \(H\) gives finite mass on the inner
quotient. The character modulus is bounded over the same compact orbit
sets, which gives absolute integrability. Open left and right stabilizers
of \(f\) give local constancy. Right invariance of \(dv\) gives the
transformation formula.
