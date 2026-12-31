# Proof of semisimple descent for twisted orbital mass

`equisingularJDescent` proves `EquisingularJDescentStatement`. The geometric
step bounds the part of the orbit transverse to the semisimple centralizer.
The measure argument compares positive functions on two groups and uses the
quotient measure only on the ambient group.

## Recovering the Jordan factors

Write $a=\operatorname{Int}(s)\theta$. Then $a(z)=z$. Use the affine linear
embedding theorem and extend the matrices to the algebraic closure with the
spectral norm. The resulting representation $\rho$ of $G(F)$ is a closed
embedding since $F$ is complete. By finite geometric outer order a positive
power $a^k$ is inner over the algebraic closure. It still preserves a Borel
pair by semisimplicity. The element inducing this inner automorphism thus
belongs to a torus, so its matrix $T$ is semisimple. In particular
$\rho(a^k(x))T=T\rho(x)$, and $T$ commutes with $\rho(z)$.

For $w=x^{-1}z a(x)$ the successive terms in a product cancel to give
$$
\rho\big(w a(w)\cdots a^{k-1}(w)\big)T
 =\rho(x)^{-1}\rho(z)^k T\rho(x).
$$
The matrices whose conjugates by $\rho(x)$ are continuous functions of $w$
form the subalgebra `recoverable`. The identity above places $\rho(z)^k T$
in it. Jordan decomposition inside the algebra recovers $T$, since the
difference from $T$ is nilpotent and commutes with it. Finite dimensionality
puts the inverse of every ambient unit in the same subalgebra whenever the
unit belongs to it. We obtain $\rho(z)^k$ and then $\rho(z)$ by the finite
binomial polynomial for powers of a unipotent matrix.

Recover both $\rho(z)$ and its inverse this way. The closed embedding using
matrix and inverse now bounds $x^{-1}zx$ in a compact set for $w$ in a
compact set. Here $w=(x^{-1}zs\theta(x))s^{-1}$, so cancellation gives compact
control of $x^{-1}s\theta(x)$. Taking the same value of $w$ as for $x=1$
also shows that the full centralizer of $zs$ is contained in $H$, the full
twisted centralizer of $s$. This gives the required inclusion for $Z$ by
`schemeCentralizer`.

`semisimpleOrbitProper` gives a compact set of cosets modulo the neutral
centralizer of $s$. As in `leftQuotient_exists_isCompact_image`, cover these
cosets by images of compact neighborhoods of representatives and pass to a
finite subcover. Only containment in the image is needed. Thus all $g$ with
$g^{-1}zs\theta(g)\in S$ for a given compact $S$ have the form $g=y k$ with
$y\in H$ and $k$ in one compact set $K$.

## Comparing Haar averages

Call a subset majorized if a measurable nonnegative function of finite Haar
integral has $Z$-average at least one there. For a measurable quotient set,
`majorized_iff` identifies finiteness of its measure with majorization of its
inverse image. One direction integrates the inequality by quotient integration.
For the other, multiply the pullback of the indicator by a continuous
normalizing function with average one on each coset.

For $y\in H$ use
$$
(yk)^{-1}zs\theta(yk)=k^{-1}(y^{-1}zy)s\theta(k).
$$
If $y^{-1}zy\in T$ for compact $T$ and $k$ varies in a compact identity
neighborhood $K$ of $G(F)$, the right side stays in a compact set. From
ambient finiteness obtain a majorant $f$ on this thickening of the subset
of $H$. In `restrict_average` integrate $f(yk)$ over $k\in K$. Its $Z$-average
is at least the positive volume of $K$. Tonelli and left invariance bound its
integral on $H$ by the integral of $f$ times the $H$-volume of
$H\cap KK^{-1}$, since each nonempty slice $\{y:y^{-1}g\in K\}$ lies in a
left translate of that compact set. Rescale to obtain the stated bound.

Conversely, use the compact representatives $K$ obtained above, choose a
compact identity neighborhood $V$ of $H$, and put $L=V^{-1}K$. For
$g=yk$ as above, all $y'\in yV$ have $(y')^{-1}g\in L$. The displayed identity
places $(y')^{-1}zy'$ in $LS\theta(L)^{-1}\{s^{-1}\}$. Use the hypothesized
majorant $b$ for that compact set. In `convolve` the function
$$
 g\longmapsto\int_H b(y')\,1_L((y')^{-1}g)\,dy'
$$
has finite integral by Tonelli and left invariance. Its $Z$-average on the
required set is at least the $H$-volume of $V$ by translating the integration
variable and restricting to $yV$. After rescaling, `majorized_iff` gives
finite quotient mass. These two implications form `mass_iff`.
