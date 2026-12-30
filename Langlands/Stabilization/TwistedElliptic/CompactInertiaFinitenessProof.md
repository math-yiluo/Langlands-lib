# Finiteness from compact adelic inertia tests

`compactInertiaFiniteness` proves `CompactInertiaFinitenessStatement`. Write
$\Gamma=\operatorname{Gal}(\bar F/F)$. The proof constructs a finite set of
places $S$ depending only on $W,C,D$ and $F$ such that every subgroup in the
statement contains every conjugate of the image of inertia at each finite
place outside $S$.

## Forcing the neighborhood condition

By `krullTopology_mem_nhds_one_iff`, choose a finite subextension $L/F$ of
$\bar F$ whose pointwise stabilizer lies in $W$. Write $j:L\to\bar F$ for
the inclusion. For each $F$-embedding $t:L\to\bar F$ different from $j$,
choose $x_t$ with $t(x_t)\ne j(x_t)$. For $t=j$ take $x_t=0$. In
`neighborhood_coefficients` the finite set $B$ consists of all the
$j(x_t)$ and all the inverses of $t(x_t)-j(x_t)$, with $0^{-1}=0$.
There are only finitely many embeddings since $L/F$ is finite.

Suppose $i:\bar F\to E$ maps $B$ into a valuation subring $V$ and that
$i(\sigma k-k)\in\mathfrak m_V$ whenever $i(k)\in V$. Set
$t=\sigma\circ j$. If $t\ne j$, then $i(t(x_t)-j(x_t))$ belongs to
$\mathfrak m_V$ but has its inverse in $V$, a contradiction. Thus $\sigma$
fixes $L$ pointwise and belongs to $W$.

## Uniform integrality

`coefficient_denominator` applies `Algebra.IsAlgebraic.exists_integral_multiples`
to $B\cup D$. The algebraic closure of $F$ is algebraic over $\mathbb Q$,
hence algebraic over $\mathbb Z$ after clearing denominators. We get one
nonzero integer $d$ such that $dk$ is integral over $\mathbb Z$ for every
$k\in B\cup D$. Any embedding maps $dk$ into $V$ by integral closedness.
Thus the image of $d^{-1}$ in $V$ suffices for integrality of this entire
set under any such embedding.

Adjoin the diagonal adele of $d^{-1}$ to $C$. In `integral_outside` the
sets of adeles integral away from a finite set of finite places form a
directed open cover, by `RestrictedProduct.isOpen_forall_imp_mem` and the
definition of the finite adeles. Compactness gives a single finite set
$S$ for the enlarged compact set.

## Specializing a test

For a finite place $v\notin S$, put $K=F_v$ and $E=\overline K$.
Take any $F$-embedding $i:\bar F\to E$ and any $\tau$ in the absolute
inertia group of $K$. Let $\sigma$ be its restriction along $i$ via
`decompositionMonoidHom`. The map in `evaluation` sends $k\otimes a$ to
$i(k)a_v$, viewing $a_v$ in $E$. Equivariance follows on pure tensors from
`decompositionMonoidHom_apply` and the fact that $\tau$ fixes $K$, and
extends by additivity.

In `local_ring` take $V$ to be `LocalGalois.closureIntegers K`. The
comparison `FiniteCompletion.mem_canonicalIntegers_iff` and
`LocalGalois.localIntegerMap` put the completed integers in $V$.
By `LocalGalois.SepClosed.mem_absoluteInertia_iff`, the residues of
$\tau x$ and $x$ coincide for every $x\in V$. Their difference gives the
required element of $\mathfrak m_V$. In particular this applies to $i(k)$
whenever it is integral. The two previous steps give $\sigma\in W$ and
both integrality tests. Hence $\sigma\in U$.

## Counting subgroups

Fix a reference embedding at each finite place. Replacing it by its
composite with $g^{-1}$ conjugates the restriction by $g$, by
`decompositionHom_comp`. We have therefore put the image of inertia in
$U^{\rm core}$ for every $v\notin S$. In `open_core` an open subgroup has
finite index by compactness of $\Gamma$. Its normal core is closed and
of finite index, hence open. The kernel of the coset action has index
at most $[\Gamma:U]!\le N!$ by `Subgroup.index_normalCore_le_factorial_index`.

The Hermite–Minkowski finiteness theorem in Galois form,
`Langlands.Stabilization.Ordinary.finite_unramified_subgroups`, gives
finitely many possible cores. By `finite_overgroups`, every subgroup
containing a given core is the preimage of a subgroup of its finite
quotient. The desired set is contained in a finite union of these finite
sets of overgroups.
