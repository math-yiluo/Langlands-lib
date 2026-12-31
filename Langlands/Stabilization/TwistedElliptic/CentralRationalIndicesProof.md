# Counting rational lifting classes

`centralRationalIndices` combines `CentralSequence.characterIndex_pos` with a
calculation of the relative index of $P=\pi B(F)$ in
$S=H(F)\cap\pi B(\mathbb A)$. Both groups are viewed in $H(\mathbb A)$.

Relate $r\in S$ to a class $c$ in the neutral fibre of
$\Sha^1(F,K)\to H^1(F,B)$ when $c$ is represented by the coboundary of a
geometric lift of $r$. The lemmas of `CentralBoundary` prove three properties.

* Every $r$ has a geometric lift. Its cocycle becomes trivial over the geometric
  adeles because $r$ lifts adelically.
* A representative of any class in the fibre becomes a coboundary in $B$.
  The trivializing element projects to a rational point of $H$, and the adelic
  trivialization of the representative places this point in $S$.
* Two classes related to $r,s$ coincide exactly when $r^{-1}s\in P$.
  The comparison uses injectivity of the extensions of rational points to
  geometric and adelic points.

The elementary `relIndex_card` lemma turns these properties into a bijection
from the cosets to the fibre and hence an equality of cardinalities. The fibre
is finite by `connectedShaFiniteness` and contains the trivial class, so its
natural number cardinality is positive.
