# A partial section over the adeles

Write $A$ for the adeles of a number field $F$. Suppose that $X$ and $U$
are affine schemes over $A$, that $X$ is smooth with geometrically
connected fibres, and that $X$ has a point over $U$. Then
`Adelic.exists_partial_section` gives a point $y:U\to X$ such that,
for all but finitely many finite places $v$, any two maps $Z\to U$ over
$A$ induce the same point of $X$ via $y$ whenever $Z$ is affine and its
structure map factors through $\operatorname{Spec} F_v$ over $A$.
The exceptional set is uniform in $Z$ and in both maps. This lets one
test agreement on overlaps of a torsor cover without assuming solubility
at the exceptional places.

In coordinates write $D=\Gamma(X)$, $W=\Gamma(U)$ and let $x:D\to W$
be the given point. The smooth model and integral lifting results
`exists_smooth_model` and `eventually_lift` supply a presentation
$D\simeq A\otimes_R B$ and compatible maps $B\to F_v$ with integral
image at almost every finite place. Use them on the first component of
$B\times R$ wherever available, and elsewhere use the second projection
followed by the given map from $R$ to the completion. Integrality gives
an $R$-algebra map $q:B\times R\to A$ by `of_integral_family`. The
idempotent $q(0,1)$ vanishes at every place where we used the first
projection. This is `partial_family`.

Mapping these coefficients to $W$, `patchPoint` combines the two points
on $B$ by the formula
\[
 b\longmapsto q(b,0)+q(0,1)x(1\otimes b).
\]
Multiplicativity follows from the orthogonality of the two summands.
Extend by the tensor product to get an $A$-algebra map $y:D\to W$. Two
maps out of $W$ with common restriction to $A$ through a good completion
kill the second summand and agree on the first. Tensor induction gives
agreement on $D$ in `exists_partial_retraction`. Passing to spectra and
using the canonical affine identifications proves the assertion on
schemes.
