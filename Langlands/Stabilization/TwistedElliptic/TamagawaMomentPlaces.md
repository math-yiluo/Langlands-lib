# Split completions and geometric nontriviality

`TraceDensity.exists_moment_place` takes a connected reductive group over a
number field and a finite set of finite places. It produces a place outside
the set where the group has a split maximal torus. Choose a maximal torus over
the original field by `maximalTorusExistence` and split its source over a
finite Galois extension by `torusFiniteGaloisSplitting`. The Chebotarev consequence
`Global.ConjugateReciprocal.exists_algHom_finiteCompletion` embeds that extension
over the ground field into a completion outside the finite set. The factorization
of the ground field map through the extension identifies direct and iterated
base changes of the torus. Thus the source over the completion is split, and
`maximalTorusBaseChange` gives maximality of its inclusion.

`TraceDensity.nontrivial_of_not_quasiSplit` shows that a connected reductive
group which is not quasi-split has a nonidentity point on some test scheme.
Otherwise the same triviality holds after extension to the algebraic closure
by `hasNontrivialPoints_baseChange_iff`. The geometric point group is then
commutative and hence solvable. The identity inclusion of the entire group is
a Borel, since a factorization through a closed subgroup supplies an inverse
to its inclusion. Applying the same argument over the algebraic closure makes
this a geometric Borel and contradicts the hypothesis.
