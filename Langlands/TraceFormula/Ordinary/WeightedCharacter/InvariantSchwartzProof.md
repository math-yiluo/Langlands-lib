# Continuous maps into the invariant Schwartz quotient

`liftCriterion` proves
[`LiftCriterionStatement`](InvariantSchwartz.md). Write $q$ for `projection`
and $e_\pi$ for `eval` on the quotient.

## Coordinates and representatives

`projection_representative` is the defining property of the test chosen
using surjectivity of the quotient map. By construction,
$e_\pi(qg)=\Theta_\pi(g)$. Evaluating the finite linear combination of
the $e_\pi$ gives `virtualEval_apply`. This gives the virtual trace
formula for $q$ and, in `virtualEval_of_match`, for any transform
with the prescribed coordinates.

To prove `ext_eval`, take representatives $f,g$ of two classes with equal
coordinates. Every $\Theta_\pi$ kills $f-g$, so the difference belongs to
the intersection of the kernels. The classes are therefore equal.
Applying this argument at every input proves `eq_projection_iff`.

## From small lifts to a continuous map

First apply `HasSmallLifts` to the entire target test space $C$. For fixed
$f$ the map $z\mapsto zf$ tends to zero as $z\in\mathbb C$ tends to zero
through nonzero values. Choose such a $z$ small enough to obtain $g$ with
$\Theta_\pi(g)=W_\pi(zf)$ for all $\pi$. The class $z^{-1}qg$ has the
desired coordinates for $f$. This is `exists_lift`.

Choose one class for each $f$. Coordinate separation and linearity of the
$W_\pi$ make the resulting function linear, and also give uniqueness.
For continuity at zero take a neighborhood $U$ of zero in the quotient.
Its inverse image under $q$ is a neighborhood of zero in $C$. The small
lift property supplies representatives in that inverse image for all
sufficiently small $f$. Their classes agree with the chosen ones by
coordinate separation. Thus the linear map takes all sufficiently small
inputs into $U$, proving continuity everywhere.

## From continuity to small lifts

Given a neighborhood of zero in $C$, take a smaller open neighborhood
$V$. Its image $q(V)$ is open by openness of the quotient projection.
Continuity of the transform at zero puts its values for sufficiently
small inputs in $q(V)$. Each such value has a representative in $V$,
and the coordinate identity gives all the required trace values for
that same representative.
