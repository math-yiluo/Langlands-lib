# Extending a symmetry of the forward operator

Let $f:H\to G$ be a morphism of affine group schemes locally of finite
type over a nonarchimedean local field. Write $Z$ for inclusion of the
unitary unramified characters of $H$ into its unramified character torus,
and $\tau$ for restriction of unitary unramified characters along $f$.

`DenseSymmetryStatement` concerns two families $J,J'$ in opposite
directions between complex normed spaces, defined on subsets of the
unramified torus of $H$. Suppose the source of $J$ is nonzero and the
families satisfy `TorusNormalization` with a product $q$ of unitary basis
pole factors and regular functions $m,d$. On a dense open subset $D$ of
the unitary torus suppose $J(Zy)$ is defined and

$$ J(Z(\tau(x)y))=J(Zy) \qquad (y,\tau(x)y\in D). $$

Then `FixedNormalization` holds with the same data. In particular,

* $q$ is invariant on the complex torus under restriction of **all**
  unramified characters of $G$.
* The residual scalar $(m/d)\circ Z$ is invariant under $\tau$ on the
  full unitary torus.
* Every balanced realization of this normalization with the given
  cleared families satisfying `ClearedFamily` is invariant under $\tau$
  there, even at zeros of $q$.

The reason to use just the forward operator is that its norm on one
nonzero vector determines the nonnegative weight $q^2m/d$ on $D$.
Continuity and the orbit criterion of `FixedPoleProductStatement` then
separate the invariance of the product and of the residual scalar.
