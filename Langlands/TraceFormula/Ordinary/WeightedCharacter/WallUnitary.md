# Unitary normalization across a rank-one wall

Let $G$ be connected reductive over a nonarchimedean local field. Fix a
cocharacter with parameter Levi $H$, a split component of $H$, a compact open
subgroup $K$ of $G(F)$ and a dynamic rank-one wall joining two gallery
vertices. Write $L$ for the wall Levi. `WallUnitaryStatement` gives a
`TransverseAxis` $(k,v)$ for $H\to L$ independently of the inducing data.

Assume `Wall.Cover` for this wall and $K$, and Iwasawa decompositions with
$K$ for both upper parabolics. For a smooth complex representation of the
literal Levi with `LeviNormalization`, the two spaces of continued pairs
and the space of invariant positive forms are inhabited. Choose any such
pairs and form. Write $J,J'$ for their continued operators in the normed
compact pictures, and $Z$ for the inclusion of the unitary twist torus.

There is a product $Q$ of unitary basis pole factors and a pair of regular
functions $m,d$ such that the following hold.

* In the rational function field, $Q^2m/d$ is the inverse of the scalar
  extracted from either composite with any vector and linear form pairing
  to one on the corresponding compact picture.
* `FixedNormalization` holds for the morphism $H\to L$. In particular the
  functions $m,d$ are nowhere zero on the unitary torus, and $Q^2m/d$ is
  nonnegative there. The two domains meet $Q\ne0$ in a dense unitary set.
  The normalization by the cleared maps $QJ,QJ'$ gives a balanced isometry
  and its inverse with real analytic columns along analytic evaluations.
  The product $Q$ is invariant under twists restricted from $L$. The
  residual quotient $\sigma=(m/d)\circ Z$ and every such balanced isometry
  are invariant under restricted unitary twists.
* `TransverseNormalization` holds for the same data. A single balanced
  family $U$ works at every unitary base point $x$. Denote the line in
  direction $v$ through $x$ by $\rho(t)$ and its complex twist by
  $\tau(it)=Z\rho(t)$. The columns of $U$ and its inverse are real analytic
  on this line. There are opposite meromorphic factors $r,s$ with
  $(Q^2m/d)(\tau(z))=(r(z)s(z))^{-1}$ near each $it$, and regularized
  quotient there equal to the phase of $\sigma(\rho(t))$.
  For any twist $y$ of $x$ by an imaginary parameter $w$, put $a=\Im w(k)$.
  Then $U(y)=U(\rho(a))$, the regularized quotient at $ia$ is the phase of
  $\sigma(y)$, and $Q(Zy)^2\sigma(y)=(r(ia)s(ia))^{-1}$ with totalized
  inverse. Both factors are analytic and nonzero at $ia$ exactly when
  $Q(Zy)\ne 0$. On the respective domains, $U(y)=r(ia)^{-1}J(Zy)$ and
  $U(y)^{-1}=s(ia)^{-1}J'(Zy)$ as linear maps.

This statement combines common Levi normalization with the compact wall
comparison. The latter gives the symmetry on a dense open set needed for
`DenseSymmetryStatement`. The transverse conclusion uses the same
one-variable factorization as `MaximalUnitaryStatement`.
