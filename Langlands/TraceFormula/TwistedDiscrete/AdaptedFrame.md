# The adapted Casimir on smooth compact-finite vectors

The shifted sum of squares in the proof of Müller–Wakatsuki, Theorem 11.1, is expressed using a central Casimir and compact directions. This module gives the invariant subspace argument for that expression on a topologically irreducible unitary representation of the adelic group. It uses the actual smooth manifold of the infinite factor.

`AdaptedFrame` specifies a finite family $X$ spanning the real tangent space and an index set $J$ of velocities of smooth curves through the identity in a subgroup $K$. It requires that

$$
Z = \sum_i X_i^2 - 2\sum_{j\in J} X_j^2
$$

belong to the center of the complex enveloping algebra. `signedSquares` is this expression with the real generators included into the complexification. `exists_adaptedFrame` applies `adelicAdaptedCasimir` when the group is connected reductive and $K$ is maximal compact.

`smoothDomain_center_scalar` proves scalar action of any central element on the space of vectors smooth for the infinite factor. If this space is zero, use scalar zero. Otherwise use the product version of Segal's theorem with the adjoint invariance proved by `adelicEnvelopingCenterConjugation`. The auxiliary complementary group in that theorem can be given the discrete topology. Its identity subgroup is then open, so the product smooth domain is the full infinite smooth domain. Only commutation and generation by the two abstract factors are needed. The assertion concerns the original adelic representation and makes no claim of invariance under open subgroups of the usual finite adeles.

`compact_direction_mem` differentiates an orbit along a curve in $K$. The orbit stays in the given finite-dimensional invariant subspace, so orthogonal projection fixes the curve of vectors. The chain rule shows that the projection fixes its derivative as well. Applying this twice to each compact direction and expanding the action of $Z$ gives `AdaptedFrame.stable`. The operator $1-\sum_i d\pi(X_i)^2$ preserves every finite-dimensional $K$-invariant subspace consisting of smooth vectors. This argument does not require the compact sum of squares to be scalar on the subspace.
