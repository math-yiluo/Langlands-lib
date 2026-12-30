# Semisimple matrices in maximal tori of connected algebraic subgroups

`Langlands.Stabilization.StandardModel.matrixSemisimpleMaximalTorus` proves
`MatrixSemisimpleMaximalTorusStatement` from [MatrixSemisimpleTorus](MatrixSemisimpleTorus.md).
Let $G$ be a Zariski-closed subgroup of $\mathrm{GL}_n(\mathbb C)$ connected in the
classical topology. If $g\in G$ acts semisimply on $\mathbb C^n$, the theorem gives a
maximal matrix torus of $G$ containing $g$. The proof passes through the maximal torus
theorem for smooth connected affine group schemes.

Borel, *Linear Algebraic Groups*, second enlarged edition (1991), assumes a
connected affine group at the start of Chapter IV (PDF p. 158). Theorem 11.10,
printed p. 151 (PDF p. 162), identifies the union of the conjugates of a fixed
maximal torus with the semisimple locus. The Lean statement takes the containment
consequence over $\mathbb C$, allowing the maximal torus to depend on $g$.
The source is `borel-1991-linear-algebraic-groups-second`, SHA-256
`7c62e6b8fdb26c0490a3cce4afbd8c9d0c02fb90a1f03e21699bd21ecdfca16e`.

## From the defining representation to a torus

Write $H$ for `MatrixClosure.scheme G` and $i$ for its closed immersion `incl G`
into $\mathrm{GL}_n$. The [closure construction](MatrixClosureScheme.md) gives
a smooth affine group scheme over $\mathbb C$. Classical connectedness of $G$
gives connectedness of $H$ by `connectedSpace_scheme`. Since $G$ is Zariski closed,
`exists_pointMap_eq` lifts $g$ to $x\in H(\mathbb C)$.

Restricting the standard representation along $i$ shows that the rational matrix of
$i$ at $x$ is `pointMap G x`, hence $g$. The theorem
[`Geometric.semisimple_of_closed_matrix`](../Geometric/Descent/GeometricTorus.md)
therefore makes $x$ semisimple in every matrix representation of $H$. Now
[`GroupScheme.semisimplePointMaximalTorus`](../../GroupScheme/Absolute/SemisimplePointMaximalTorusProof.md)
gives a maximal torus $t:T\to H$ and a point $y\in T(\mathbb C)$ mapping to $x$.
Consequently $g$ lies in the matrix image $S$ of $T(\mathbb C)$ under $i\circ t$.

## Maximality on complex points

`MatrixClosure.isMaximalMatrixTorus_pointsSubgroup` proves maximality of $S$ for
any maximal torus $t$ of $H$, independently of connectedness of $G$.
By [`isMatrixTorus_pointsSubgroup`](MatrixTorusScheme.md), $S$ has the required
diagonal character parametrization after conjugation. It lies in $G$ by `pointMap_mem`.

Suppose $S\subseteq U\subseteq G$ for a matrix torus $U$. Its closure scheme $D$
is a split torus by `isSplitTorus_scheme`. The inclusion $U\subseteq G$ gives
a closed immersion $j:D\to H$ by `range_incl_mono`, factorization through $i$
and `IsClosedSubgroup.of_comp`. The image of $T(\mathbb C)$ in $\mathrm{GL}_n$
lies in $U$, hence in the image of $D(\mathbb C)$. Since $T$ is smooth, it is reduced
and locally of finite type. Thus `SubgroupFunctor.exists_factor_of_algClosed_points`
gives a homomorphism $f:T\to D$ compatible with the maps into $\mathrm{GL}_n$.
Cancelling $i$ gives $j\circ f=t$.

By `IsMaximalTorus.of_comp`, $f$ is a maximal torus of $D$. Since $D$ is a torus,
`IsMaximalTorus.isIso_of_torus` makes $f$ an isomorphism. The two images in
$\mathrm{GL}_n$ thus have equal subgroup functors by `SubgroupFunctor.range_iso_comp`.
On complex points this gives $S=\overline U$ by `mem_pointsSubgroup_incl_iff`.
In particular $U\subseteq S$, which proves $U=S$ without having to assume that
the given parametrized subgroup $U$ is closed.
