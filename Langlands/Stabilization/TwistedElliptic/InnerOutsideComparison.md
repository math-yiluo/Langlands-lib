# Recognizing the outside comparison on geometric adelic points

`Enlargement.Inner.exists_outsideMap_iff` gives a criterion for the
homeomorphism in `GlobalOutsideMap` from `SpecialTransport`. Fix an inner
enlargement \(Y\), a geometric adelic point \(x\) of \(H\) and a finite
set \(s\) of places. Let \(S\) be the subgroup of `Y.stabilizer x`
trivial on \(s\), and let \(T\) be the corresponding subgroup in the
adelic image of \(i:I\to H\). Write \(j_B,j_H\) for extension of adelic
points to \(\overline F\otimes_F\mathbb A_F\).

A uniformly corrected outside map exists if and only if there is a geometric adelic point
\(y\) of \(I\) for which
\[
 \operatorname{Int}(i(y)x)\,Y.e\big(j_B(S)\big)=j_H(T).
\]
Here \(Y.e\) acts on geometric adelic points. The criterion leaves the
existence of \(s\) and \(y\) open. Its content is that this equality of
sets already gives all the required topology.

## Transport and continuity

`GeometricTransport.transport` applies a geometric isomorphism of group
schemes to points over any algebra over \(\overline F\), using the two
affine base change equivalences. It commutes with change of coefficients.
`GeometricTransport.conjugate` specializes to the geometric adeles and
composes with conjugation by a fixed point \(z\). Its inverse has the same
form for the inverse isomorphism and the inverse image of \(z^{-1}\).

The continuity argument extends the universal point construction of
`InnerStabilizerClosedProof`. Write \(X=B(\mathbb A_F)\), with \(B\)
affine, and \(R=C(X,\mathbb A_F)\). Extend the universal \(R\)-point
of \(B\) to \(\overline F\otimes_F R\), transport it and conjugate it by
the image of \(z\) under the constant-function inclusion. Evaluating at
\(g\in X\) gives the conjugated transport of \(j_B(g)\) by naturality.

Suppose this value equals \(j_H(f(g))\) on an adelic subgroup. Each regular
function on \(H\) applied to the universal construction gives a tensor
\(t\in\overline F\otimes_F R\) whose specialization on the subgroup is
\(1\otimes a(g)\), where \(a(g)\) is that coordinate of \(f(g)\).
`continuous_of_tmul` chooses an \(F\)-basis of \(\overline F\) and an
index where the coordinate of \(1\) is a nonzero scalar \(c\). At this
index the coefficient of \(t\) is a continuous function with values
\(c\,a(g)\) on the subgroup. Multiplication by \(c^{-1}\) proves
continuity of \(a\). The affine point topology now gives continuity of
\(f\). This uses only the topology of ordinary adelic points.

Finally, for affine groups extension is injective by evaluation of regular
functions and injectivity of the right tensor inclusion. The set equality
therefore supplies mutually inverse functions. Applying continuity to
both gives `GeometricTransport.exists_homeomorph`. The converse of the
outside criterion follows by surjectivity of the given homeomorphism.
