# The diagonal quotient measure is determined by the Weil identity

For a locally compact nontrivially normed ultrametric field $F$, take
$G=\mathrm{SL}_2(F)$ with its Borel structure, the diagonal subgroup
$M$, and Haar measures $dg,dt$ on $G,M$ with the norm-one units of $M$
of mass one. For any measure $dq$ on $Q=G/M$ satisfying `IsWeilQuotient`,
`eq_sliceMeasure` gives

$$
  dq = p_*(dg|_B),\qquad
  p(x)=xM,\qquad B=\{x : H_{\bar B}(x^{-1})=0\}.
$$

Here $H_{\bar B}$ denotes `heightLower`. The right side is the measure
constructed in [SLTwoSlice](SLTwoSlice.md). Both `sigmaFinite_sliceMeasure`
and `sigmaFinite_of_weil` give σ-finiteness, the latter for arbitrary $dq$
as above.

## Testing on a slice

`measureReal_sliceMeasure` and `eq_sliceMeasure_of_weil` work for a
measurable group with jointly measurable multiplication, a subgroup $M$,
and any measurable $B$ with $dt\{t:yt\in B\}=1$ for every $y$. If $s$
is measurable and $p^{-1}(s)\cap B$ has finite mass, its indicator is
an integrable complex test. Integrating along a fiber gives exactly the
indicator of $s$, because $p(yt)=p(y)$. Thus the Weil identity implies
equality of the two **real-valued** measures of $s$.

To recover the extended measures, suppose the quotient is covered by a
sequence of measurable sets with strictly positive finite slice masses.
On each such set a quotient mass of infinity would give real value zero,
contradicting the equality just proved. Both masses are therefore finite
on the set and all its measurable subsets. Equality of real values on
those subsets gives equality of restrictions, hence equality of measures.
This argument only uses the Weil identity on integrable functions.

## Width exhaustion for SL₂

`quotientWidth` at $p(x)$ is $H_{\bar B}(x^{-1})-H_B(x^{-1})$.
The diagonal scaling identity from [SLTwoTorusQuotient](SLTwoTorusQuotient.md)
makes this independent of the representative. It is continuous by quotient
descent and nonnegative by `heightUpper_le_heightLower`. On $B$ the first
row norm of $x^{-1}$ is one. The second is the exponential of the width,
hence at least one. Their maximum is the Cartan radius of $x^{-1}$, equal
to the radius of $x$. Consequently the part of $B$ with width at most
$r\ge 0$ lies in the compact Cartan cutoff at $r$ from
[SLTwoCartan](SLTwoCartan.md). It contains the open integral subgroup,
where both row norms are one. This gives the required positive finite
masses for the cover by nonnegative integer bounds. Finally inversion
invariance of $dt$ converts `measure_heightSlice_fiber` to the fiber
normalization used above.
