# Pairing twisted indices over an ordinary parabolic

`Adelic.OrbitPairingStatement` is a finite-dimensional assertion about
`relativeCoefficient`. Write $a_I$ for that integer at $H-p$ with
ordinary lower index $Q$. The height conditions on $Q$ are

$$
\alpha(H-T_1)>0,\qquad \varpi^Q_\alpha(H-p)\le 0\quad(\alpha\in Q).
$$

Here $Q$ denotes the simple Levi roots and the weights use its coroot
subspace. The statement takes the connected reductive group, its
maximal split torus, a generic cocharacter, relative reflection data
and an automorphism fixing the pair with a transport of the standard
subgroups, as in `Adelic.diagonal`.

For fixed $T_1,p$, a single $r>0$ gives $\alpha(H)\ge-r$ throughout
every Levi with $a_I\ne0$. This bound comes before choosing the
error $d$ for approximate invariance or the desired lower bound $t_0$
for a large orbit. It can therefore be used to obtain the support
estimate fixing $d$ and the radical estimate fixing $t_0$.

Suppose at least one coefficient is nonzero and each simple root
value differs by at most $d$ from its successor under the based
permutation. The second conclusion asks for $B>0$ uniform in $Q,H$,
allowing dependence on $d,t_0$. Either all simple root values have
absolute value at most $B$, or there is a single orbit $o$ disjoint
from $Q$ and a number $t\ge\max(1,t_0)$ such that

* $\alpha(H)\ge t$ on the orbit and $|\beta(H)|\le Bt$ for all simple roots,
* $a_I=a_{I\cup\{o\}}$ whenever $o\notin I$.

The two indices then have opposite signs in `relativeKernel`. Removing
one whole orbit changes the number of omitted orbits by one.

## Origin

Labesse–Waldspurger, *La formule des traces tordue*,
`labesse-waldspurger-2012-friday-morning-seminar`, folder SHA-256
`5ec894a8148b92d96ef54d26f3245627224c138065bd401f535c05ec7a13cd71`,
file `1204.2888.tex`, SHA-256
`05ed4ee94565290cfd17270875e0febc0ab9683afa14101cca9873cea70611ae`,
lines 9592–9605 and 9885–9921. This is an auxiliary criterion for
direct cancellation in the product of the two chamber functions in
the proof of Theorem 9.1.2. Its motivation is to find an orbit where
both the additional relative root tests and the deleted orbit weight
test hold. The criterion concerns the coefficients before the further
expansion of that product in the source.
