# Transport of special points into admissible tori

Fix a number field, a quasi-split chart with twist $\theta^*$ and a twisted
inner form $D$. Let $X$ be special data for $D$, with point $q$, and let
$Y$ be an endoscopic torus for the chart. Suppose $r=y^{-1}q\theta^*(y)$
belongs to the geometric points of the ambient torus of $Y$. Assume for
every Galois element $\sigma$ that conjugation by $\sigma(y)y^{-1}$ on
the geometric stable centralizer $I_q$ agrees with conjugation by some
$c_\sigma\in I_q$.

`SpecialToralTransportStatement` asserts `D.Identifies X.point r y`.
In particular there are special pairs over $q$ and $r$ for which $y$
witnesses equivalence. No continuity of the choices $c_\sigma$ is assumed.

This internal criterion separates the condition on a geometric transporter
from the cochain comparison in `EndoscopicPairStatement`. It uses the
inner action condition in `LPair.Special` and the same transporter in
the sense of `TwistedInnerForm.Identifies`.
