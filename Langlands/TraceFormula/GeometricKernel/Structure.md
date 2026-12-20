# Rational Levi decomposition and the two radical actions

`Adelic.StructureStatement` concerns an affine connected reductive group
$G$ locally of finite type over a number field $F$ in `Type`. Fix a maximal
split torus with monomorphic inclusion and a generic cocharacter. Let
$\theta$ be an algebraic automorphism with a based action `b` satisfying
`b.Transports`, the transport identities for the standard parabolic, Levi
and radical on all test schemes. Choose any union $J$ of orbits of `b.perm`.
Write $\tau$ for the induced adelic automorphism.

For the corresponding standard parabolic, use the rational images $P,M$,
the radical scheme $U$, the adelic group $N=U(\mathbb A_F)$ and its lattice
$\Lambda=U(F)$ as in `Adelic`. The assertion consists of the following facts.

* $U$ is smooth, connected and unipotent.
* $P$ is contained in the rational group and contains $\Lambda$.
  Conjugation by $P$ preserves $N$ and $\Lambda$.
* Membership in $P$ and in the positive split centre is invariant under $\tau$.
* Multiplication gives a bijection $M\times\Lambda\to P$.
* For each $m\in M$ the map $n\mapsto m\tau(n)m^{-1}$ is a topological
  group automorphism of $N$ preserving membership in $\Lambda$.

These are the structural inputs for the parabolic kernel. Conjugation
by $P$ occurs when translating the arguments of the kernel. The second
action arises when unfolding the rational sum with the factor $m$ fixed.
The bijection is in ordinary group coordinates. For a twisted point
$d\delta_0$ with $d=mr$, the product in twisted coordinates is
$(m\delta_0)\theta^{-1}(r)$.

## Origin

Labesse–Waldspurger, *La formule des traces tordue*,
`labesse-waldspurger-2012-friday-morning-seminar`, folder SHA-256
`5ec894a8148b92d96ef54d26f3245627224c138065bd401f535c05ec7a13cd71`,
file `1204.2888.tex`, SHA-256
`05ed4ee94565290cfd17270875e0febc0ab9683afa14101cca9873cea70611ae`,
lines 4499–4508 and 4525–4538 give the twisted Levi decomposition and
stability of the standard factors. Lines 9443–9456 and 10265–10272
use these subgroups in the kernel. The assertion separates the rational
points of the Levi decomposition from the adelic action and records
the topology and lattice explicitly. Invariance of the positive split
centre is functoriality under an algebraic isomorphism, as in
`Global.AdelicIntertwiningNormalizedLevi`.
