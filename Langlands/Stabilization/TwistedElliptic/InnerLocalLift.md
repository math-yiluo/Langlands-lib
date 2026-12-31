# Lifting points over geometric local coefficients

Let $\pi:G\to H$ be a surjective morphism locally of finite type of affine
algebraic groups over a number field $F$. At a place $p$ put $V=F_p$ and
$K=\overline F$. Then `GeometricTransport.localMap_surjective` says that
$G(K\otimes_F V)\to H(K\otimes_F V)$ is surjective. `localLift` chooses
one preimage and `localMap_localLift` gives its defining identity. This
choice is separate at each place.

First consider a surjective group morphism locally of finite type over a
field $k$. A point lifts over an algebraically closed field by
`exists_algClosedPoint_lift`. This also gives lifting over any reduced
finite algebra over an algebraically closed field. Indeed, the algebra
is Artinian and splits as the product of its residue fields, each of
which is algebraically closed. The points assemble by `affinePointPi`.

For `lift_finite_algebra` suppose $k$ has characteristic zero, $B$ is
finite formally unramified over $k$, and $W$ admits a $k$-algebra map
from every finite extension of $k$. Given $B\to W$ and a point of $H$
over $B$, extend first to $\bar k\otimes_k B$, a reduced finite algebra
over $\bar k$, and lift there. For $G$ affine of finite type,
`Elliptic.exists_levelMap_eq` puts the lift over $L\otimes_k B$ for a
finite Galois extension $L/k$. The lifting identity holds there because
$H$ is affine and the coefficient extension is injective. Now use a map
$L\to W$ together with $B\to W$ to obtain the lift over $W$.

For the local assertion descend the given point of $H$ to $E\otimes_F V$
for a finite Galois extension $E/F$, again by `exists_levelMap_eq`.
Apply the finite algebra argument to the groups over $V$, with
$B=V\otimes_F E$ and $W=V\otimes_F K$. Separability gives formal
unramifiedness, and `GeometricLocalTensor.finite` and
`GeometricLocalTensor.infinite` provide the maps from finite extensions
of $V$. Naturality of `Lie.affineBaseChangeEquiv` and commutativity of
the tensor product identify the projected point with the original one.
