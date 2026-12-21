# Rational Levi coordinates and normalizers on the adelic radical

`Langlands.TraceFormula.GeometricKernel.Adelic.kernelStructure` proves
[`Adelic.StructureStatement`](Structure.md). The argument works with points:
a point of a group scheme over $S$ is a morphism $S\to G$ over
$\operatorname{Spec}F$. The rational points are the points over
$\operatorname{Spec}F$, and `AdelicGroupPoints.rational` composes them with
$\operatorname{Spec}\mathbb A_F\to\operatorname{Spec}F$. Write $\iota$ for this map.
A group-scheme morphism $f$ acts on points by $x\mapsto x\circ f$, and
`map_rational` records that $f$ commutes with $\iota$.

Throughout, $J$ is the union of the orbits in $I$. Write $\mathcal P_J$,
$\mathcal M_J$ and $\mathcal U_J$ for the standard parabolic, Levi and unipotent
subgroup functors. Let $p$, $l$ and $u$ be the represented inclusions
`Standard.parabolicHom`, `Standard.leviHom` and `Standard.unipotentHom`.

## Orbit unions are fixed by the based action

`image_roots` proves `b.image (roots b.perm I) = roots b.perm I`.
Since $\sigma(a)$ and $a$ lie in the same cycle of $\sigma$,
`orbit_perm_apply` gives $\operatorname{orbit}(\sigma a)=\operatorname{orbit}(a)$.
The value of `b.perm` at a simple root is its image under the torus
automorphism (`BasedAction.perm_val`). Hence a root lies in the orbit union
exactly when its image does: for one inclusion apply `b.perm`, for the
other apply `b.perm.symm`. The roots of an orbit union are simple
(`roots_subset`), so `b.Transports` applies at $J$. Rewriting with
`image_roots` gives
$$\mathcal P_J=\theta^*\mathcal P_J,\qquad \mathcal U_J=\theta^*\mathcal U_J .$$
By `comp_mem_iff`, a point $x$ of $\mathcal P_J$ or $\mathcal U_J$ then
satisfies $x\circ\theta\in\mathcal P_J$ exactly when $x\in\mathcal P_J$, and
likewise for $\mathcal U_J$.

## Point descriptions

The radical functor `radical` is the range of $u$. By
`Standard.isRepresentedBy_unipotentHom` it equals $\mathcal U_J$ (`radical_eq`).
The definitions of `parabolic`, `levi` and `lattice` give the following
descriptions. The first two also use `map_rational` and the representability
statements `Standard.isRepresentedBy_parabolicHom` and
`Standard.isRepresentedBy_leviHom`.

* `mem_parabolic_iff`: $x\in P$ if and only if $x=\iota(q)$ for a rational
  point $q\in\mathcal P_J(F)$;
* `mem_levi_iff`: the same for $M$ and $\mathcal M_J(F)$;
* `mem_lattice_iff`: $n\in\Lambda$ if and only if $n=\iota(q)$ for a rational
  point $q$ of the radical.

`standardLevi_le_standardParabolic` and
`standardUnipotent_le_standardParabolic` give $M\le P$ and $\Lambda\subseteq P$
(`levi_le_parabolic`, `lattice_mem_parabolic`). Then $P\le\Gamma$ is immediate
(`parabolic_le_rational`).

## Conjugation by the parabolic

`conj_mem_radical` works on an arbitrary test scheme $S$. Suppose
$g\in\mathcal P_J(S)$ and $v\in\mathcal U_J(S)$. Then
`mem_standardParabolic` gives $g$ in the dynamic parabolic $P(\zeta)$ for
every cocharacter $\zeta$ satisfying `IsStandardCocharacter i ν J`, and
`mem_standardUnipotent` gives $v$ in each dynamic unipotent group $U(\zeta)$. `Dynamic.conj_mem_unipotent` gives $gvg^{-1}\in U(\zeta)$,
hence $gvg^{-1}\in\mathcal U_J(S)$. On adelic points this proves that $P$
normalizes $N$ (`parabolic_conj_mem_unipotent`). The adelic points of $P$
lie in $\mathcal P_J(\mathbb A_F)$ (`mem_standardParabolic_of_mem_parabolic`).
On rational points it gives the lattice statement (`parabolic_conj_lattice`):
write $t=\iota(q_0)$ and $r=\iota(v)$; then
$q_0vq_0^{-1}$ is a rational point of the radical and
$\iota(q_0vq_0^{-1})=trt^{-1}$.

## The automorphism and the split centre

The adelic automorphism $\tau$ acts by $x\mapsto x\circ\theta$, so
`adelicPointsIso_rational` gives $\tau(\iota q)=\iota(q\circ\theta)$.
In `adelicPointsIso_mem_parabolic`, the inclusion $p\in P\Rightarrow\tau p\in P$
follows from $\mathcal P_J=\theta^*\mathcal P_J$. For the converse, write
$\tau p=\iota(q)$. Put $q'=q\circ\theta^{-1}$; it lies in $\mathcal P_J(F)$
because $q'\circ\theta=q$ (`inv_hom_comp`). Then $\tau(\iota q')=\tau p$, and
$\tau$ is injective, so $p=\iota q'\in P$. Invariance of the positive split
centre is `Endoscopy.Truncation.adelicPointsIso_mem_canonicalSubgroup_iff`. It
uses the affine instance obtained from `isAffine_of_isAffineHom`.

## The product decomposition

`Standard.parabolicStructure` makes the Levi-first multiplication
$\mu:\mathcal M\times\mathcal U\to\mathcal P$ an isomorphism. It also provides
the smoothness, connectedness and unipotence of the radical scheme. These are
the fields of its `IsUnipotentRadical` component, and they give the first three
conjuncts. By `comp_subgroupMultiplication`, `MonObj.mul_comp`,
`Standard.leviToParabolic_comp` and `Standard.unipotentToParabolic_comp`
(`mul_comp_parabolicHom`),
$$(x\circ l)\,(z\circ u)=(\mu\circ(x,z))\circ p .$$
In `exists_leviLatticeEquiv` the map $(m,r)\mapsto mr$ is shown to be bijective.

* Injective: write $m_k=\iota(x_k\circ l)$ and $r_k=\iota(z_k\circ u)$. Then
  $m_1r_1=m_2r_2$ becomes an equality of images under $\iota$. The map $\iota$
  is injective (`AdelicGroupPoints.rational_injective`), $p$ is a monomorphism
  (`Standard.isRepresentedBy_parabolicHom`), and $\mu$ is an isomorphism. These
  give $(x_1,z_1)=(x_2,z_2)$.
* Surjective: write $t=\iota(y\circ p)$. Let $(x,z)$ be the components of
  $y\circ\mu^{-1}$. Then $m=\iota(x\circ l)\in M$ and
  $r=\iota(z\circ u)\in\Lambda$ satisfy $mr=t$.

The equivalence is `Equiv.ofBijective` of this map, so
$e(m,r)=mr$ by definition.

## The twisted action on the radical

For $m\in M$, `exists_unipotentAut` takes the composite of $\tau$ with
conjugation by $m$ (`conjEquiv`), a topological group automorphism of the
adelic group. It restricts this automorphism to $N$ by `restrictEquiv`, which
needs $m\tau(x)m^{-1}\in N\iff x\in N$. This holds because $\tau$ preserves $N$
(`adelicPointsIso_mem_unipotent`, from $\mathcal U_J=\theta^*\mathcal U_J$) and
conjugation by $m^{\pm1}\in P$ preserves $N$. The value at $n$ is
$m\tau(n)m^{-1}$ by definition.

For the lattice, write $m=\iota(q_0)$ with $q_0\in\mathcal P_J(F)$.

* If $n=\iota(v)$ with $v$ rational in the radical, then
  $q_0(v\circ\theta)q_0^{-1}$ is rational in the radical. Its image is
  $m\tau(n)m^{-1}$.
* Conversely, suppose $m\tau(n)m^{-1}=\iota(w)$. Then
  $v=(q_0^{-1}wq_0)\circ\theta^{-1}$ is rational in the radical, and
  $\tau(\iota v)=m^{-1}\iota(w)m=\tau(n)$. Injectivity of $\tau$ gives
  $n=\iota(v)\in\Lambda$.

`kernelStructure` assembles these results.
