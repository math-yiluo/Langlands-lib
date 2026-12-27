# Combining separate bounds on split orbits

`FiniteScalarAlong fam Q A u` means that the functions
$b\mapsto \varphi_Q(u(b)g)$, for all $\varphi\in A$ and all base points $g$,
lie in a common finite-dimensional complex space. The map `u` takes its
values in the ambient adelic group. For the inclusion `splitPoint fam R`
this is `FiniteScalarOrbits fam Q R A`. Restricting along any map of
parameter sets preserves the property.

## Two factors

`FiniteScalarAlong.mul` combines bounds for two commuting families of
translations. Each variable separately has a common finite-dimensional
space, since the other translation can be absorbed into the base point.
The conclusion holds along any map with image in the product of the two
images. No regularity of a choice of factors is needed.

The linear algebra is `finite_joint_restriction`. Write the functions as
$v(b,c,x)$ with the form and base point grouped into $x$. The bound for
$b$ and `finiteDimensional_transpose` give a finite-dimensional span $V$
of the functions $(c,x)\mapsto v(b,c,x)$. If $T$ is the common space in
$c$, evaluation at $x$ maps $V$ linearly into $T$, by induction on the span.
For any pair $f,g$ of parameter maps the desired functions are in the image
of the linear map from $\operatorname{Hom}(V,T)$ sending $l$ to
$y\mapsto l(v(f(y),\cdot,\cdot))(g(y))$.

## One more simple root

For a simple root $\alpha$, `IsRootSection fam α d` prescribes the simple
root logarithms of a positive torus point $d(r)$. They are $r$ at $\alpha$
and zero elsewhere. Central coordinates are arbitrary. `exists_rootSection`
uses `TorusFrame.exists_crd_eq` with central coordinates zero and divides by
the scale of the selected root. No homomorphism property is required.

For $R=Q\cup\{\alpha\}$, `IsRootSection.factor` writes the ambient image
of every positive split point for $Q$ as a product of a positive split
point for $R$ and `torusPoint fam (d r)`. The proof takes the torus point
from `exists_torus_of_positiveSplitComponent`. Its positivity follows from
`map_p_positivePointMap` and injectivity of the torus inclusion. Its
logarithm annihilates $Q$. Removing the factor $d(r)$ with $r$ equal to
its $\alpha$-logarithm therefore leaves a point with zero logarithms on
$R$. The positive torus lifting theorem `positiveTorusSplitComponent` puts
it in the image of the required split component. The two factors commute
by additivity and injectivity of the logarithm on the positive torus.

`FiniteScalarOrbits.of_rootSection` combines this factorization with the
two-variable argument. It proves a bound for the full split component of
$Q$ from bounds along the component of $R$ and along the chosen section,
both for the same family of $Q$-constant terms.
