# The geometric stabilizer inclusion and its differential

Given an inclusion $i:I\to H$ over $F$, write $c:(B_V)_E\to H_E$ for
`comparisonIso` attached to the geometric isomorphism $e$ and a point
$z\in H(E)$. The homomorphism `comparisonInclusion` is
$c^{-1}\circ i_E$. A closed immersion remains closed under this
construction. By `comparisonIso_rational` the subgroup of $B_V(E)$
obtained by `pointImage` consists of points whose images in $B(E)$ are
carried into $i(I(E))$ by the transport followed by conjugation by $z$.
Indeed, testing the image of a map composed with $c^{-1}$ amounts to
applying $c$ and testing the original image.

Suppose the new inclusion descends to $j:J\to B_V$, with a recovery
isomorphism $r:J_E\simeq I_E$. The recovery equality gives
$c\circ j_E=i_E\circ r$. Evaluation of this equality, followed by
`comparisonIso_apply` and naturality of the affine pullback equivalences,
gives `recovery_apply` on all $E$-algebras.

On dual numbers over $E$, take the kernel of reduction at the identity.
For affine $J$ and $I$, the maps `Lie.kernelBaseChangeLinearEquiv` and
`Lie.targetEquiv` for $r$ give a linear isomorphism of the two Lie kernels
over $E$. Applying `recovery_apply` to a kernel point shows that this
single linear map makes the two ambient dual-number evaluations agree
after transport and conjugation. This is `recovery_differential`.
