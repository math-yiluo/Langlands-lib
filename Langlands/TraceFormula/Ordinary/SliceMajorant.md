# A summable bound for all central translates of spectral slices

For a `TraceFamily` $D$, a test $f$, a left invariant measure $dg$ finite on
compact sets and a system of disjoint `SpectralSlices` $S$ inside $s$,
`TraceFamily.sliceMass` assigns to $i$ the real sum
$$
 M_i=\sum_{\pi\in S_i,\ c_D(\pi)\ne0}
           |c_D(\pi)\operatorname{tr}\pi(f)|.
$$
Here $c_D$ is the coefficient of the family and the character uses $dg$.
This is an internal estimate derived from `TraceFamily.expansion_support`
and `TraceFamily.trace_translate`.

With `Estimated` on $s$, `TraceFamily.slice_majorant` proves that $M$ is
summable and bounds the absolute trace on $S_i$ at every translate
$x\mapsto f(zx)$ by an element $z$ of a central subgroup. In the proof,
the disjoint union of the slices restricted to nonzero coefficients
injects into the support in $s$. The norm series of the character
expansion on this support converges since the expansion has complex values.
Restriction along the injection and summation of the nonnegative series
in fibres give summability of $M$. Translation multiplies the character
contributions by inverse unitary central characters, so the triangle
inequality gives the same bound for every $z$. The slices may omit classes.

`DiscreteComponent.term_slice_majorant` applies this argument to a single
term with finite profiles at the specified radius, regarded as a family
with one member of weight one. The slices use the component's full label
fibre. The estimate therefore retains contributions even if other terms
cancel them in the full coefficient. Restricting the translate estimate to
each slice and applying `TraceFamily.projected_expansion` also gives
integrability of its central translates multiplied by the prescribed
character on the principal quotient with its probability measure.
