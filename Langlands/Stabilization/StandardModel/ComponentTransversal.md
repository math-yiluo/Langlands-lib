# Finite elliptic transversals and the quotient law

`reps` constructs a finite transversal under $G^0$ for the elliptic classes
in every component of a reductive complex matrix group. This supplies the
finiteness required on the elliptic side of Arthur's Theorem 8.1 in §8 of
*Unipotent Automorphic Representations: Global Motivation*.

If there is an elliptic element $s$, it has finite order. Choose $k>0$
with $s^k=1$ and a maximal torus $T$ of its connected centralizer. The
conjugacy result `ComponentSlice.overlap` moves every elliptic class into
$sT$. If the component has no elliptic element the empty set suffices.

To prove finiteness on $sT$, group the parameters $t$ according to the
weight coincidence pattern of $t^k$. There are finitely many patterns by
`EllipticTorus.patterns`. Fix $t$ with $st$ elliptic in one pattern and
let $C=C_{G^0}(st)$. Any $x\in C$ commutes with $(st)^k=t^k$, hence
with $u^k$ for all $u$ having this pattern. Since $T\subseteq C$, all
such $u^k$ belong to $Z(C)$, which is finite. Each power fibre on $T$ is
finite by taking coordinate ratios with one solution, giving roots of
unity. Thus only finitely many elliptic elements occur on $sT$. Take one
representative from each orbit meeting this finite set.

The intermediate `finite_of_center` works with any chosen subgroups at
the points of $sT$ that contain $T$ and centralize the corresponding point.
It bounds any subset on which their centers are finite. This also applies
to full centralizers in the commuting-pair comparison.

`enumerations` combines the component transversals using `union_ell` and
restricts a full Weyl fibre to the given union. This proves `SigmaEnumerations`
independently of the comparison of weights. `finite_input` now applies the
torus image and connected centralizer results in the finite central isogeny
induction, and `quotient` gives `SigmaQuotient` for the constants defined
by `ConnectedTransversal`. `compare` transports an equality for one sample
to every allowed choice on that union. In particular `connected_compare`
gives the connected identity without any disconnected comparison hypothesis.
