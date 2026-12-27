# Adelic changes of positively graded coordinates

Let $k$ be a number field and let $P$ be a polynomial self-map on a
finite coordinate space, preserving positive weights as in
`GradedPolynomial`. If $P$ is surjective on $k$-points, then
`measurePreserving_apply` proves that evaluation on $\mathbb A_k^ι$
preserves every additive Haar measure. This is an internal change of
variables result for use in unipotent coordinates.

Write $T$ for `linearChange`, the additive homeomorphism induced by the
linear part of $P$. It is defined over any commutative topological
$k$-algebra by mapping the matrix and its inverse into that algebra.

1. `shift` is the difference $P(T^{-1}x)-x$. By `eq_of_block` and
   invertibility of every graded block, $T^{-1}$ preserves agreement in
   each grade. The triangularity of the nonlinear remainder in
   `GradedPolynomial` therefore gives `shift_congr`. The shift is continuous
   by polynomial evaluation. Thus `measurePreserving_finiteTriangularTranslation`
   applies to the map sending $x$ to `shift` at $x$ plus $x$, for the
   product of coordinate Haar measures.
2. `measurePreserving_linearChange` uses the lattice of vectors with
   principal adele entries. It is discrete by coordinatewise discreteness,
   and a product of compact representative sets meets every coset. Both
   matrices for $T$ and $T^{-1}$ have rational entries, so they carry the
   lattice into itself. `WeilSiegel.exists_finiteAddTransversal_of_compact`
   and `IsFiniteAddTransversal.measurePreserving` now give invariance of
   adelic Haar measure under $T$.
3. Composing the two maps gives $P$. Uniqueness of Haar measure up to a
   scalar removes the product normalization.
