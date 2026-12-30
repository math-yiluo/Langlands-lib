# Detecting a closed subgroup by conjugate evaluations

Let \(L/F\) be Galois, let \(K\) be another extension field of \(F\),
and fix an \(F\)-algebra map \(\varphi:L\otimes_F K\to E\) into a
nonzero commutative algebra. `conjugateEvaluation` composes \(\varphi\)
with the action of an automorphism of \(L/F\) on the first factor.

`eq_zero_iff_conjugateEvaluation` proves that these maps detect zero.
Their common kernel is a Galois-stable ideal, since precomposing one
of the maps with an automorphism gives another map in the family.
By `GaloisIdealDescent.map_groundIdeal_eq` the ideal is extended from
its contraction to \(K\). This contraction is either zero or the unit
ideal. The second case would force the whole tensor product into the
kernel of a unital map to a nonzero ring.

For a closed immersion of affine groups \(I\to H\),
`mem_range_iff_conjugateEvaluation` applies this test separately to
the values of the defining equations of \(I\) on an \(H\)-point.
Thus membership over \(L\otimes_F K\) is equivalent to membership in
the image over \(E\) after every conjugate evaluation. When membership
at \(\varphi\) implies membership at each of its conjugates,
`mem_range_iff_of_conjugateEvaluation` reduces the test to \(\varphi\)
alone. The field hypothesis on \(K\) is used for the contraction of
the common kernel and applies in particular to a completion of \(F\).
