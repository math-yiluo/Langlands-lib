# Descent and centralizer tests in a geometric chart

These four lemmas separate the group-scheme arguments for the real example
from the matrix computations. They concern the pinned chart and the
quasi-semisimplicity condition in Labesse (2004), III.2 and III.4.9.

* `descend_twist` descends a geometric automorphism commuting on points
  with the coefficient action. `PinnedTwist.inner_on_schemes` with inner
  element one gives invariance of the actual morphism. Galois descent of
  that isomorphism supplies the twist over the reals.
* `quasiSplit_of_points` starts with an invariant Borel on geometric
  points. Smoothness of the Borel gives reducedness and local finite type.
  The closed subgroup therefore has Galois-invariant range. Invariance over
  the full overlap allows descent of the Borel, proving quasi-splitness.
* `quasiSemisimple_one` moves a preserved geometric Borel pair to the given
  chart by the inverse group isomorphism. The intertwining identity carries
  preservation of the two ranges to the twist at the identity.
* `full_one` uses the endpoint description of the full centralizer. At the
  identity its members are the fixed points of the geometric twist. If the
  matrix $X$ of a point and the matrix $Y$ of its twisted image satisfy
  $Y P X^t=P$, then $X P X^t=P$ is equivalent to $X=Y$. Right cancellation
  uses the transpose of the inverse point's matrix and $P^2=1$. Injectivity
  of the coordinates converts the resulting matrix equality to equality of
  points.
