# One simple root and two twisted standard indices

`Langlands.TraceFormula.TwistedParabolic.singleRootTable_of_simpleRelativeRoots_eq_singleton`
proves [SingleRootTable](SingleRoot.md) whenever the generic cocharacter
$\nu$ has simple system $\Delta=\{\alpha\}$. The hypotheses on $G$ and $i$
are those of the table. The field is arbitrary.

The full standard parabolic is $G$ by `standardParabolicEndpoints`.
Pullback by the identity preserves both members of the minimal pair by
`SubgroupFunctor.comap_id`, so [based](BasedProof.md) supplies a based
action for the identity.

Now take any automorphism with any based action. Its permutation of
$\Delta$ is the identity because all elements of $\Delta$ agree. The orbit
quotient also has at most one element, and the orbit of $\alpha$ gives one.
Thus every nonempty subset of orbits is the full set. Taking the union of
the selected orbits and counting the omitted ones gives the following table.

| Selected orbits | Levi roots in $\Delta$ | Exponent | Sign |
| --- | --- | --- | --- |
| None | $\varnothing$ | $1$ | $-1$ |
| All | $\{\alpha\}$ | $0$ | $+1$ |

For any relative reflection data and any vector $v$, the identity
permutation comparison [tauHat_one](CutoffProof.md) gives Arthur's cutoff
at each of these Levi indices. By `ArthurRelative.tauHat_eq`, the empty
index tests the strict inequality $\varpi_\alpha(v)>0$, where
$\varpi_\alpha$ is the full fundamental weight. Hence the cutoff vanishes
on the wall. At the full index there are no inequalities, so the value is
always $1$.
