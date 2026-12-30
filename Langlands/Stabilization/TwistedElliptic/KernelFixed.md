# Fixed classes in the last torus

Let $T$ be a number-field torus. The group `fixedClasses T` consists of
the Galois invariants of the geometric adelic points modulo the diagonal
geometric points, with the quotient taken before the invariants. The
lemma `finite_fixed_image` shows that any homomorphism from this group
to an abelian group which kills classes of invariant adelic points has
finite image. The application is to the third component of a total cycle.

## Descent to one splitting field

Fix a finite Galois splitting field $E/F$. Given an invariant class, take
an adelic representative $P$. For each absolute automorphism $\sigma$,
$P^{-1}\sigma P$ is diagonal. The diagonal map is injective, so the unique
geometric points representing these ratios form a cocycle. This cocycle
is locally constant since the orbit map of $P$ is locally constant.
On the subgroup fixing $E$, `GlobalTateNakayama.kernel_coboundary` writes
it as $b^{-1}\sigma b$. Thus dividing $P$ by the diagonal of $b$ gives
a representative fixed by that subgroup.

The lemma `fixed_tensor` expands each fixed tensor in a basis of the
adeles over $F$. Its coefficients lie in $E$ by Galois descent. Applying
this argument to affine coordinates gives a representative over
$E\otimes_F\mathbb A_F$ in `fixed_level`. As $T_E$ is split, this class
is the evaluation of a tensor of idèle classes with cocharacters. The
tensor is invariant under $G=\operatorname{Gal}(E/F)$ by injectivity and
equivariance of evaluation.

## Passage to degree-zero Tate cohomology

For `value_norm`, lift an arbitrary tensor through the idèle class
projection, evaluate on points, and take the product of all $G$-conjugates.
Its extension to geometric adeles is invariant and projects to the
evaluation of the tensor norm.

Choose an invariant tensor representing each element of the given image.
If two choices agree in degree-zero Tate cohomology, their difference is
a norm. The corresponding ratio of classes therefore has an invariant
adelic lift and maps to the identity. The choices give an injection of
the image into the finite group of `KernelTensor.finite_zero`, applied to
the global fundamental class and the cocharacter lattice of $T_E$.
