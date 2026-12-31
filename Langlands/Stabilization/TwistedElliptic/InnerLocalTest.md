# A single geometric test for the local stabilizer

Fix a place $p$, its completion $V$, and a field $E$ containing $V$ and
$\overline F$ compatibly over $F$. `GeometricTransport.localEvaluation`
sends $a\otimes b$ in $\overline F\otimes_F V$ to the product of the two
images in $E$. Its composite `localTest` with specialization evaluates
geometric adeles at $p$.

`Enlargement.Inner.testStabilizer` is the subgroup of $B(E)$ carried to
the enlarged stable subgroup by the inner isomorphism followed by
conjugation by the evaluated representative. For an admissible
representative, the following two consequences of
`transportAt_map_mem_iff` describe this test.

* The subgroup is stable under automorphisms of $E$ over $V$. Indeed
  the evaluation intertwines such an automorphism and its restriction to
  $\overline F$, by the formula on pure tensors. The stable subgroup is
  defined over $F$, so applying the automorphism preserves membership.
* A $V$-point belongs to `localStabilizer` exactly when its extension to
  $E$ belongs to the test subgroup. The closed immersion test of
  `InnerLocalEvaluation` gives an equivalent family of tests over $E$ by
  conjugating the embedding of $\overline F$. All these maps give the
  same image of the $V$-point. The comparison formula therefore makes
  each test equivalent to the one with the chosen embedding.

The second assertion uses the whole family to detect vanishing in the
tensor product. It requires no injectivity of the individual evaluation.
