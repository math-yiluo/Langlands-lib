# The archimedean part of the projected compact

For the upper Borel chart of the split diagonal torus $M$ in
$G=\mathrm{SL}_2$, let $K$ be its adelic maximal compact subgroup.
`archLevi` is the inverse image of the Levi projection of $P\cap K$
under the inclusion $M(F_\infty)\to M(\mathbb A)$. The lemma
`le_archLevi` shows that every compact subgroup of $M(F_\infty)$ lies
in `archLevi`. This is a projection assertion. A lift in $P\cap K$
may have a nontrivial unipotent coordinate.

The two `compact_conj_le_maximal` lemmas extend the reasoning of
`InfinitePlaceMaximalCompactConjugacy` and
`InfiniteAdelicMaximalCompactConjugacy` to a compact source subgroup
with maximal compact target. At a single infinite place, use a closed
self-adjoint matrix realization of the connected reductive group after
completion. `PolynomialStarCompactConjugacy.exists_conj_unitary` puts
the compact source inside the unitary subgroup by conjugation. The
maximal target is conjugate to the whole unitary subgroup in that
realization. Assemble the conjugators place by place, using that a
maximal compact in the product is the product of its projections.

Apply the result to the diagonal image of the given archimedean
compact subgroup. Its conjugate lies in the inverse image of $K$ at
infinity. In `mem_compactLevi_of_conj`, write the inverse conjugator
as $pk$ by Iwasawa decomposition. For $m$ central in the Levi with
$k^{-1}p^{-1}i(m)pk\in K$, we get $p^{-1}i(m)p\in P\cap K$ with
projection $m$. This applies because the torus is commutative.
`archLevi_maximal` also proves compactness using closedness and the
compact infinite projection of `compactLevi`.

This auxiliary result explains how translations of torus tests in the
outside coefficient pairing of Arthur, *A stable trace formula I.
General expansions*, §3, can be lifted to compact translations in the
split upper Borel picture over a number field.
