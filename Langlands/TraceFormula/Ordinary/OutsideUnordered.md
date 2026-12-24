# Unordered opposite factors at the origin

This is a derived symmetry of the outside coefficient in Arthur, *A stable
trace formula I. General expansions*, §3, (3.7)–(3.8). For a local factor
\(B\) define

\[
 B^{\mathrm{pair}}(z)=B(z,0)\,\overline{B(\bar z,0)}.
\]

Interchanging the two factors independently at different places leaves
each paired value unchanged. `Satake.r_paired_zero` shows that equal scales
and paired values for corresponding weights imply equality of the two
continued coefficients at the origin, assuming finite order for each
family.

For a partial product \(f\), `symmetricValue` is the product with its
conjugate reflection. `HasEulerProduct.symmetric_germ` multiplies the
Euler products on a common right half-plane, where equality of paired
values gives equality of the products. The identity principle for
meromorphic functions gives agreement on punctured neighborhoods of all
points.

The equal scales give the same two vertical lines in the normalizing
ratios. Pulling the germ identities back along those lines shows that the
products of the two ratios agree on punctured neighborhoods. Passing to
the opposite quotients and using continuity of the normalized phases
gives equality of `symmetricPhase`, including at the singular points.

The logarithmic derivative of this product at zero is twice that for
the original phase. Indeed, both factors are nonzero and their
logarithmic derivatives at zero agree by
`PartialL.FiniteOrder.phaseSlope_reverse`. Consequently the two original
slopes agree at zero. Substitution in every term of the finite slope
polynomial gives the coefficient identity, since all root coordinates
of the origin vanish.
