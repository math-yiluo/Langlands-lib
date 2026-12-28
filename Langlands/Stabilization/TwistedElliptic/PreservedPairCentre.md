# Centralizing the stable centralizer

`QuasiSplitChart.centerJ_of_commute_I` proves the centrality implication of
Labesse, *Stable twisted trace formula: elliptic terms* (2004), II.2.1,
used to split the cochain of a special pair in III.4.4. It suffices to
commute with the connected centralizer and one preserved torus by
`QuasiSplitChart.J_eq`. The connected centralizer is contained in the
stable one. For the torus we show that the element lies in it.

Over the algebraic closure, take the sum of the positive coroots of the
pinning. Its pairing with every root is nonzero, and the pinned
automorphism fixes it by permutation of the coroots. Conjugate the pinned
Borel pair to the preserved pair by $x$. Then $x$ and $q\theta(x)$
transport the pinned pair to the same pair. Simple transitivity of the
Weyl group on the Borels containing the pinned torus shows that their
ratio centralizes that torus. Thus the conjugated cocharacter is fixed
by $\operatorname{Int}(q)\theta$. It factors through the full centralizer,
and through its identity component by connectedness of the source.

An element centralizing the stable centralizer therefore centralizes the
conjugated cocharacter on rational points over the algebraic closure.
Reducedness of the multiplicative group promotes this equality to one of
morphisms. After conjugating back, `genericCentralizer` identifies the
cocharacter centralizer with the centralizer of the pinned torus, which
is the torus itself by `maximalTorusCentralizer`. Transporting forward
proves the required membership and hence commutation.

The lemmas `conjugated_range` and `pair_centralizes` compare the actions
on a transported pair. The lemma `fixed_implies_neutral` places the
values of a fixed cocharacter in the identity component, and
`mem_preserved_torus` gives the torus membership just proved. These four
lemmas also apply to the fixed torus argument in `SpecialCentreProof`.
