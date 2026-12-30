# Detecting a Levi centralizer at one rational point

For a cocharacter $\chi$ of a group scheme $G$ over a field $F$ of
characteristic zero, `cocharacterAtTwo` is the rational point $\chi(2)$.
The following consequences for affine groups locally of finite type
provide a way to distinguish rational flags by conjugating one element.

* `mem_dynamicCentralizer_iff_commute_two` identifies the rational points
  of the dynamic centralizer with the elements commuting with $\chi(2)$.
* `finite_range_conjugate_cocharacterAtTwo` proves that any pairwise
  commuting family of rational conjugates $g_i^{-1}\chi(2)g_i$ has finite
  range. The indexing type may be infinite.

The construction combines `affineLinearEmbeddingStatement` with
`GeneralLinear.exists_innerIso_comp_eq_diagonalCocharacter`. In the
resulting faithful representation the diagonal entries at $2$ are
$2^{e_j}$, where $e_j$ are the integral weights. Distinct integers give
distinct entries by injectivity of the rational embedding in $F$.
Thus a matrix commuting with this diagonal preserves the weight blocks,
which gives membership by the block Levi description and the pullback
formula for dynamic centralizers. The other implication is evaluation
of the torus centralizer condition. For finiteness, apply
`finite_range_transportedDiagonal` to the matrices of the conjugating
points and use injectivity on rational points.
