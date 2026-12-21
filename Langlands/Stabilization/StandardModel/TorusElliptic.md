# Elliptic classes in the double-plane case

Arthur, *The Endoscopic Classification of Representations*, §5.2, pp. 263
and 265, singles out components that reverse orientation on every doubled
orthogonal block. Mok, *Endoscopic Classification of Representations of
Quasi-Split Unitary Groups*, arXiv v5, §6.2, pp. 160–161, uses the same
criterion for (6.2.1) and computes the coefficient in Proposition 6.2.1.
The following generalization separates that calculation from the
identification of the centralizer of a particular parameter.

## Coordinates

`PlaneAction G s x` describes a representative $s\in G$ with $s^2\in G^0$
and a continuous homomorphism
$$d:(\mathbb C^\times)^I\longrightarrow G^0$$
onto the identity component with finite kernel. Conjugation by $s$ on the
image of $d$ is given upstairs by inversion on the coordinates where
$x_i=-1$ and the identity on the others. For a doubled orthogonal block,
the connected rotations act in isotropic coordinates by
$\operatorname{diag}(z,z^{-1})$, and exchanging the two lines inverts this
action. A finite kernel allows the rotations to be projected to a quotient
by central scalars. The cover and the conjugation law are hypotheses.

## Geometric calculation

`TorusEllipticStatement` takes a finite index type $I$ and sets $q=|I|$.
The component is $G^0s$. Each of its elements is elliptic in the sense of
the declaration `Elliptic` in `SigmaData` exactly
when every sign is negative. In that case every element is conjugate to
$s$ by $G^0$. Its centralizer **inside** $G^0$ has trivial identity
component and component group of order $2^q$.

For any list of representatives expressed as a finset satisfying `EllReps`,
the cardinality is one in the elliptic case and zero otherwise. For any
function $\sigma$ of the type `Sigma`, `eWeight` therefore evaluates to
$2^{-q}\sigma(1)$ in the elliptic case and zero otherwise. Here $1$ is
the trivial subgroup in the same matrix group. The normalization
$\sigma(1)=1$ is separate. This statement concerns the geometric weight
before the global component-group denominator or an endoscopic datum
coefficient is applied.
