# A normalized quotient measure for the diagonal subgroup of SL₂

Let $F$ be a locally compact nontrivially normed ultrametric field,
$G=\mathrm{SL}_2(F)$ with a Haar measure $dg$, and $M$ its diagonal subgroup.
`exists_normalized_weil` gives a Haar measure $dt$ on $M$ whose norm-one
units have mass one, and a measure on $G/M$ satisfying `IsWeilQuotient`.
The construction requires no prior choice of quotient measure.

The set `heightSlice` is $B=\{x\mid H_{\rm lower}(x^{-1})=0\}$, where
$H_{\rm lower}$ is the logarithm of the maximum norm in the first row.
The height is continuous since that row is nonzero. For $t\in M$, left
multiplication scales the first row by $t_{11}$, so
\[
 H_{\rm lower}((yt^{-1})^{-1})=H(t)+H_{\rm lower}(y^{-1}).
\]
Consequently the set of $t$ with $yt^{-1}\in B$ is one level of $H$.
The prescribed level lies in the height lattice by `heightLower_mem`.
`measure_height_eq` gives that level mass one for any normalized $dt$.

`isWeilQuotient_sliceMeasure` uses `integral_sliceMeasure` in `WeilSlice`
to push $dg|_B$ to the quotient. The right invariance of $dg$ is
`rightInvariant_group` in `SLTwoWeil`, and the diagonal subgroup is
homeomorphic to $F^\times$, giving σ-finiteness of its Haar measure.
Finally `nonempty_uniformizer` and `Uniformizer.norm_set_eq` identify the
norm-one units with a compact open subgroup. `Measure.haarMeasure` for this
positive compact set supplies the claimed normalization.
