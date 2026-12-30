# Computing the two commutators

`alignedCommutators` proves
[`AlignedCommutatorsStatement`](AlignedCommutators.md), assuming the
extension of the first correction to the enlarged torus. Write $Z$ for
its geometric morphism at $\sigma$ and $K$ for the accompanying
extension on classes. For an enlarged ambient torus point $y$ use the
right factor

$$
c(y)=f'(Z(y))\,B.V_\sigma(Q.v(y))
$$

in the target ambient covering torus. Here $f'$ is the map from the
stable covering torus. The expression is a morphism over the algebraic
closure, since its two factors take values in a common torus.

First take geometric points. A local product decomposition specializes
over the algebraic closure, so $y$ has an original torus part $x$.
The central difference leaves conjugation unchanged. The defining
property of $Z$ gives $Z(y)=B.Z_\sigma(x)$ and the quotient coordinate
is $Q.v(y)=v(x)$. Apply `Correction.actT` at $\sigma^{-1}x$. In the
target ambient group write $a$ for the image of $x$ under the aligned
map and $c$ for the projection of $c(y)$. The assumed conjugation
identity gives $g(ca)g^{-1}=a$, hence $aga^{-1}=gc$. Pulling this back
along the isomorphism of geometric point groups and using the square of
the covering tori gives the projected identity for the ambient action.

On the enlarged stable torus $Q.v$ is trivial, so only the factor
$f'(Z(y))$ remains. The stable square of the alignment and the
compatibility of the two source covers give the projected identity
for the stable action, with right factor $Z(y)$ before applying $f'$.

Apply the [two lifted action lemmas](AlignedLiftedActions.md) to the
Galois translates of the adelic points. Projection to classes gives
$K.Z_\sigma$ on the stable side and its image times the prescribed
quotient correction $\varphi.V_\sigma$ on the ambient side. Both use
the same extension $K$.
