# A level spectrum for many selections

Let $\rho$ act isometrically on a complex inner product space $E$, let $D$ be a subspace, and fix a subgroup $K$ and finitely many norm-one directions $X$. The elliptic estimate in Müller–Wakatsuki, *On the absolute convergence of the spectral side of the twisted trace formula*, arXiv:2607.18870v3, Theorem 11.1, around (11.1), motivates counting at a fixed level. Here we derive the passage from an ambient count to the simultaneous bound needed for `EllipticRows`.

`FixedSpectrum` specifies subspaces $D_s$ indexed by $s\in\mathbb C$. They consist exactly of the $K$-fixed vectors in $D$ satisfying `SmoothEigenrow` for $X$ and $s$. They are finite dimensional and pairwise orthogonal, and the closure of their sum contains all of $D^K$. For every $R\ge 1$ and finite set $U$ with $1+|s|\le R$ on $U$, assume
\[
 \sum_{s\in U}\dim_{\mathbb C}D_s \le C R^b.
\]
The spectral resolution and this polynomial bound are inputs. No assertion of their existence for an automorphic representation is made here.

## Projection and basis extension

Suppose $W\le D$ is complete and invariant. Its orthogonal projection commutes with the action. By self-adjointness we can move this projection from the row vector to the input vector of every matrix coefficient. `SmoothEigenrow.starProjection` thus preserves both smoothness and the eigenvalue equation. The same commutation preserves fixed vectors, giving `FixedSpectrum.project_mem`.

Take orthonormal bases of the finite-dimensional $W\cap D_s$ and extend their union to a Hilbert basis of $W$. Every original basis vector has $s\ne0$ by `SmoothEigenrow.one_le_re`. Every additional vector $y$ is orthogonal to each intersection by expansion in the finite basis. Testing against the projection of each $x\in D_s$ gives $\langle y,x\rangle=0$. By closure this holds on $D^K$. For an arbitrary fixed vector $v\in E$, its projection to $W$ lies in $D^K$, so $\langle y,v\rangle=0$ as well. This proves `FixedSpectrum.exists_basis`, including orthogonality to fixed inputs outside $D$.

## Counting across selections

`FixedSpectrum.count_orthonormal` groups an arbitrary finite collection of orthonormal rows by scalar. The rows at $s$ are linearly independent in $D_s$, hence their number is at most its dimension. If $|s|\le R$ and $R\ge1$, the ambient count at $2R$ gives a total of at most $C2^bR^b$.

For pairwise orthogonal complete invariant subspaces $W_j\le D$, the bases from `exists_basis` form one orthonormal family indexed by pairs $(j,i)$. Mark additional rows by zero. Apply the preceding count to the nonzero entries and use `EllipticRows.of_normOne` to obtain `FixedSpectrum.exists_ellipticRows`. The constant is independent of the number of selections, and the argument does not require a countable set of labels.
