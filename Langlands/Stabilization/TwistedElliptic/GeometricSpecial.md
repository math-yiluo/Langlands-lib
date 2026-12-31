# The special locus and geometric twisted orbits

`TwistedInnerForm.GeometricallySpecial D p` says that some geometric translate of the image of the rational point \(p\) is a special point. A special prenorm of \(p\) would give this property. The definition permits the cochain witnessing specialness to differ from the cochain obtained by translation. The distinction matters for detecting a missing geometric orbit using invariant functions.

## The full centralizer in the norm test

Write \(C\) for the full geometric twisted centralizer and \(I\) for the stable subgroup at \(p\). Suppose \(x\) translates the chart image of \(p\) to a special point \(q\) with cochain \(a\). At a Galois element \(\sigma\), the translated cochain value \(w=xu_\sigma\sigma(x)^{-1}\) and \(a_\sigma\) satisfy the same descent equation at \(q\). Thus \(w a_\sigma^{-1}\) stabilizes \(q\). Pulling back by the group isomorphism conjugated by \(x\) gives an element of \(C\). Specialness says that the action of \(a_\sigma\) on the stable subgroup at \(q\) is conjugation by a member of that subgroup. Consequently `geometric_factor` writes the pullback of \(w\) as \(dz\), with \(d\in C\) and \(z\) commuting with \(I\).

Suppose \(\sigma^2=1\) and each such \(z\) commutes with \(C\) and satisfies \(\sigma(z)z\in C\). Then \(\sigma(dz)dz=\sigma(d)(\sigma(z)z)d\in C\). By `norm_transport` this gives the necessary condition `full_norm_mem` on the pullback of \(u_\sigma\sigma(u_\sigma)\) by the original group isomorphism.

## Degree four

`unitary_geometric_obstruction` uses the matrix hypotheses of `SpecialPrenormMatrix` with an injective representation. The three stable matrices constructed there force the image of every element commuting with \(I\) to be scalar of fourth power one. Injectivity implies commutation with all of \(C\), and the unitary action on scalars puts the norm in \(C\). But the prescribed cochain gives the scalar \(-a^2\) with \(a^4=-1\), which fails to preserve the form \(\operatorname{diag}(1,1,1,-1)\). This rules out any special point on the geometric orbit, without assuming connectedness of \(C\).

This is an internal strengthening of the norm argument in `SpecialPrenormObstruction`. The matrix data remain hypotheses here.
