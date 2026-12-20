# The pinned inverse transpose and the rank-one kernel

For $\mathrm{GL}_2$ over $\mathbb Q$, use the rational base point of the
inverse transpose space adjusted by the signed antidiagonal matrix.
`pinned` is the isomorphism `Endoscopy.Truncation.pinnedIso` in dimension
two. Its matrix formula is $g\mapsto J\,{}^tg^{-1}J^{-1}$ with
$J=\left(\begin{smallmatrix}0&1\\-1&0\end{smallmatrix}\right)$.
The signed antidiagonal preserves the standard choice of simple root
vector under this involution. The simple root has a singleton orbit,
so the parabolics in the sum are the full group and the upper triangular
Borel with signs $+1,-1$, just as for the identity. The centre still
enters through the full average in `GLTwo.average`.

For an algebraic automorphism $\theta$ write $\tau$ for its adelic action.
In left coordinates `twistedGroupKernel` and `twistedBorelKernel` use

$$
 \sum_{g\in G(\mathbb Q)}\omega(y) f^1(x^{-1}g\tau(y)),\qquad
 \int_{N(\mathbb Q)\backslash N(\mathbb A)}
 \sum_{p\in B(\mathbb Q)}\omega(y) f^1(x^{-1}p\tau(ny))\,dn.
$$

`twistedDiagonal` subtracts the sum of translated Borel diagonals with
`GLTwo.cutoff` from the group diagonal. `twistedQuotientDiagonal` uses
a chosen quotient representative. These functions can be evaluated
for arbitrary inputs. Their intended use is with the identity and
`pinned`, a unitary character trivial on the rational points and the
positive centre, and a test pulled back to the group.

For the two cases the same positive diagonal is useful. `ray u` is
$a(u)=\operatorname{diag}(e^{u/2},e^{-u/2})$ at infinity and the identity
at the finite places. `InSiegel C u x` means $x=b\,a(u)k$ for $b,k\in C$
with $b$ upper triangular. The definition leaves compactness of $C$ and
a lower bound on $u$ to estimates that use it.

## Origin

Labesse–Waldspurger, *La formule des traces tordue*,
`labesse-waldspurger-2012-friday-morning-seminar`, folder SHA-256
`5ec894a8148b92d96ef54d26f3245627224c138065bd401f535c05ec7a13cd71`,
file `1204.2888.tex`, SHA-256
`05ed4ee94565290cfd17270875e0febc0ab9683afa14101cca9873cea70611ae`,
lines 4085–4100 for the inverse transpose model, 4525–4538 for standard
parabolics, 5641–5658 for height, 8617–8623 and 9443–9456 for the two
kernels and 9513–9519 for the signed sum. Changing the base point by $J$
conjugates the inverse transpose by $J$. The ray removes the common
scalar from a positive diagonal and retains its log ratio.
