# A rational chart between quasi-split groups

Let $E$ be the geometric group isomorphism in a twisted inner form from
$G$ to a quasi-split chart group $H$. When $G$ is also quasi-split,
`MW.exists_central_translation` produces $y\in H(\bar F)$ such that
$u'_\sigma=y u_\sigma\sigma(y)^{-1}$ is central for every $\sigma$.
Over a number field, `MW.exists_rational_translation` also gives an
$F$-isomorphism whose scalar extension is $\operatorname{Int}(y)E$.
These are internal descent results for the lifting argument.

## Aligning the pinnings

Use `quasiSplitClosurePinning` on both groups. Over the algebraic closure,
`pin_iso` first gets an equivalence of based root data by aligning the
tori and bases via inner conjugacy. `pinnedIsomorphism` gives a pinned
isomorphism $f$ between the chosen pinnings. Factor $E f^{-1}$ by
`PinnedTwist.exists_pinned` as a pinned automorphism followed by an inner
automorphism. Composing the pinned part with $f$ and undoing the inner
factor gives a pinned isomorphism $e=\operatorname{Int}(y)E$.

## Comparing Galois conjugates

The argument of `PinnedTwist.fixed_of_inner` extends to two different
pinnings. The lemma `conjugate_square` transports the torus square into
base-change coordinates, conjugates there, and transports back. Thus a
Galois conjugate of $e$ also identifies the two pinned tori. If it equals
$\operatorname{Int}(n)e$, the inner automorphism normalizes the target
torus. Each simple-root vector on the target comes from one on the source
by $e$. Take a preimage of the latter vector's index under the Galois
permutation on the source. Compatibility of the differential with Galois
conjugation, applied at that preimage, shows that $\operatorname{Int}(n)$
sends the given vector to a simple-root vector on the target. Now
`PinnedTwist.inner_trivial` gives $\operatorname{Int}(n)=1$.

The translated chart satisfies
$e(\sigma g)=u'_\sigma\sigma(e(g))(u'_\sigma)^{-1}$ on geometric points.
In `descent_law`, `FixedTate.conjHom_rational` and
`PinnedTwist.group_descent_on_points` convert this equation into the
scheme identity ${}^\sigma e=\operatorname{Int}((u'_\sigma)^{-1})e$.
Equality on points suffices since the source over the algebraic closure
is smooth and reduced. The preceding argument makes this inner
automorphism trivial. Consequently $u'_\sigma$ commutes with all geometric
points, giving membership in the scheme centre by
`InnerFormCochain.isCentralPoint_of_commute`. Finally the discrepancy in
the point equation can be replaced with $1$. Applying `descent_law` again
and `MarkedIndex.invariant_iso` yields the isomorphism over the number field.
