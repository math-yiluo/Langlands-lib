# Polynomial changes of positively graded coordinates

`GradedPolynomial k ι` gives positive integer weights on the coordinates
and one polynomial over the field $k$ per coordinate. The polynomial
in position $i$ is weighted homogeneous of weight $w_i$. The definition
is an internal model for changes of coordinates on unipotent radicals.
`apply` evaluates this family over a commutative $k$-algebra.

For finite `ι`, `linear` collects the coefficients of $X_j$ with
$w_j = w_i$ and `block r` keeps just the weight $r$ rows of this
matrix, acting by the identity on the other grades.

* `triangular` shows that $P_i(x)-(Lx)_i$ depends only on coordinates
  of weight strictly less than $w_i$, where $L$ is `linear` after scalar
  extension. Positivity forces any monomial involving a variable of
  weight at least $w_i$ to consist of that variable alone. Thus for
  inputs agreeing below $w_i$ the difference of the two evaluations
  agrees with evaluation on the difference, which is linear there.
* `eq_of_block` cancels an invertible block by keeping one input on
  that grade and the other input elsewhere.
* `block_isUnit` assumes surjectivity of $P$ on $k^ι$. By induction on
  $r$, choose a preimage of a target supported in degree $r$. Its
  components of degree less than $r$ vanish by successively cancelling
  the lower blocks. The weight $r$ output therefore comes from the
  linear part alone. This proves surjectivity of the extended block
  matrix, hence its invertibility. Cancelling one grade at a time gives
  injectivity of the entire matrix and thus `linear_isUnit`.

The argument uses the monomial and evaluation lemmas from
`GradedFormallySmoothPolynomial` and `CyclicWeightCoordinates`. It
requires no assumption on the cardinality of the field.
