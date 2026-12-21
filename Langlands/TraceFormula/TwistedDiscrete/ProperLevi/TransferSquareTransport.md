# Transport of regularity regions and rational intertwining measures

The standard operator at the identity integrates along the second radical modulo
its rational intersection with the first radical. The lemmas here derive two
comparisons needed for the transfer square, before continuation in the parameter.

* `regular` pulls back the target parameter through the parabolic isomorphism.
  After composing the source embedding with the ambient isomorphism, the two
  parabolics and their Levis have equal ranges. The comparison of root
  presentations gives a sufficient depth for the composed embedding. Ambient
  invariance then returns to the original embedding.
* `radical_mem` identifies membership in the adelic radicals by the commuting
  squares of the parabolic and radical maps, using the inverse radical map
  for the converse.
* `integral` turns a pointwise finite sum identity on the second radical into
  the same identity for the intertwining integrals. The isomorphism on the
  second radical respects its rational subgroup and normalized Haar measure.
  The identity Weyl representative and `radical_mem` for the first radical
  therefore identify the discrete subgroups defining the two left quotients.
  The resulting measurable equivalence preserves the discrete quotient
  measures. On quotient representatives, invariance of the inducing forms
  gives the stated pointwise identity for the actual integrands. Change of
  variables and finite additivity of the integral finish the argument, using
  integrability of the target terms.
