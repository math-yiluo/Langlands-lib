# Matching matrices at a place

`TraceDensity.ConjugateOver` expresses simultaneous conjugacy of two
matrix families after entrywise application of a ring homomorphism. In
`Enlargement.Inner.Matched.conjugate_at_place` the families are indexed by
elements $g$ of the source of an outside comparison $e$. They are the
matrices of the projections of $g$ and $e(g)$ at a place $p$ under a
matched pair of representations. The coefficient homomorphism is

$$
F_p\longrightarrow \bar F\otimes_F F_p,\qquad t\longmapsto 1\otimes t.
$$

The theorem holds for every place, including those on which both
projections are trivial. The conjugating matrix may depend on the place
and the comparison but works for all $g$.

## From geometric points to algebras

Write $\alpha$ for the inner isomorphism and $A$ for the matrix in
`Matched`. Interpret $A$ as a rational point of the base change of the
general linear group. The two maps $\operatorname{Int}(A)\circ\rho$
and $\tau\circ\alpha$ over $\bar F$ agree on rational points by the
matching hypothesis, using naturality of the coefficient comparison.
Smoothness gives reducedness of the base changed source. The source is
locally of finite type and the target is separated, so `ext_of_points`
from `InnerAction` gives equality of morphisms.

`GeometricTransport.intertwine_algebra` evaluates this equality over
any commutative $\bar F$-algebra in the scalar tower. The base change
equivalence commutes with each representation. The inner automorphism
acts by conjugation by the constant point of $A$. Applying the matrix
description of general linear points gives the asserted intertwiner.
In `conjugate_over`, an additional conjugation by a point $z$ on the
target side multiplies this intertwiner on the left by $\tau(z)$.
Naturality of the matrices under scalar extension gives the formula for
families defined over a smaller coefficient ring.

## Specialization

At each place `OutsideMap.local_formula` gives the hypothesis of
`conjugate_over` with the displayed coefficient map. The conjugator is
$z=i(y_v)x_v$ outside the exceptional set. On the exceptional set both
projections are trivial and one can take $z=1$. This argument
uses the full local tensor algebra and requires no choice of an embedding
of the algebraic closure into a local algebraic closure.
