# Restriction of a cocycle through an intermediate base

Let $U$ be a scheme over $S$ and $G$ a group scheme over $S$. Suppose
$b:T\to S$, $c:R\to T$ and $d:R\to S$ satisfy $d=b\circ c$. Given a
cocycle for $G_T$ on $U_T$, `restrictVia` expresses its pullback to $R$
as a cocycle for $G_R$ on $U_R$ using the single base change along $d$.
The construction takes the usual `Cocycle.baseChangePullback` and
transports it by the canonical composition isomorphisms on the group and
on the cover, acting covariantly on coefficients and contravariantly on
the cover. This lets one compare restrictions from the number field and
from the adeles on the same cover of a completion.

`cohomologous_of_restrictVia` maps a cohomology relation back by the
inverse isomorphisms. `restrictVia_refine` is naturality in the cover,
using the naturality of the pullback comparison and of the adjunction
counit. For `restrictVia_baseChangePullback`, start with a cocycle on
$U$ itself. `baseChangePointsEquiv_base_comp` identifies the two ways
of evaluating its pullback in the original group. The projections to $U$
agree by the first projection formula for the inverse pullback comparison.
Naturality of the cocycle then gives equality with the direct pullback.
