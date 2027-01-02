# Lower unipotent coordinates on the split diagonal quotient

Let $G=\mathrm{SL}_2(F)$ for a locally compact nontrivially normed
ultrametric field $F$, and let $D$ be its diagonal torus. Write $K$ for
the integral subgroup and $n(v)$ for the lower shear with entry $v$.
`rootMeasure` is additive Haar measure $dv$ giving the closed unit ball
mass one. Use Haar measure $dg$ on $G$ with arbitrary normalization.

`lowerCoordinates` sends $(k,v)$ to $k n(v)$ and `lowerQuotient` sends it
to $k n(v) D$. The theorem `map_lowerCoordinates` gives

$$
  (k,v)\mapsto k n(v) \quad\text{with pushforward}\quad
  dg|_K\otimes dv\ \longmapsto\ dg|_{\mathrm{heightSlice}}.
$$

Consequently, if $dt$ gives the diagonal units mass one and $dq$ is the
Weil quotient measure for $dg,dt$, `measurePreserving_lowerQuotient`
identifies the pushforward to $G/D$ with $dq$. The compact factor uses
$dg|_K$ including its full mass. `quotientWidth_lowerQuotient` computes
the width at $k n(v)D$ as $\log\max(\|v\|,1)$ for $k\in K$.

These are internal consequences of `SLTwoWidthVolume` and
`SLTwoQuotientMeasure`. By `mem_heightSlice_iff_shear` and `shear_fiber`,
the set of $v$ with $x n(-v)\in K$ is empty off the slice and a translate
of the closed unit ball on it. For a measurable set $A\subseteq G$,
compute the product measure of the pairs $(x,v)$ with $x\in A$ and
$x n(-v)\in K$ first in $v$ and then in the reverse order. Right invariance
of $dg$ permits the substitution $x=k n(v)$ in the second computation.
The quotient formula follows from `eq_sliceMeasure`. The width computation
uses `exp_quotientWidth_of_mem` and `radius_of_shear_mem` with shear $-v$.
