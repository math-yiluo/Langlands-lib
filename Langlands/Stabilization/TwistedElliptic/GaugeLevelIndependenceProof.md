# Eventual equality of finite volumes on one group

`gaugeLevelIndependence` proves the fixed-group assertion of
[SimplyConnectedTamagawaOne](SimplyConnectedTamagawaOne.md). For two levels on
one connected reductive group the finite volumes agree exactly for all
sufficiently large finite sets of places. This strengthens the convergence
in [RationalGaugeIndependenceProof](RationalGaugeIndependenceProof.md).

## The product formula on finite sets

For \(q\in F^\times\) write \(w_p(q)=|q|_p^{1/2}\), with the normalized
absolute value of [TraceProductRescale](TraceProductRescale.md). The finite
places at which \(|q|_p\ne 1\) form a finite set by
`hasFiniteMulSupport_norm_finiteProjection_diagonal`. Adjoin the infinite
places. Outside this set \(w_p(q)=1\), so for any larger finite set \(s\)
the product over \(s\) is a value of the infinite product. Uniqueness of
this value and `hasProd_gramFactor` give
\(\prod_{p\in s} w_p(q)=1\).

For two levels \(a,b\), [the local calculation](RationalGaugeChange.md)
gives nonzero \(q,\Delta\in F\) such that for every place \(p\) and set \(D\)
the local slice masses satisfy
\[
 L_{a,p}(D)=\frac{w_p(q)}{w_p(\Delta)}L_{b,p}(D).
\]
Here \(\Delta\) is the Gram determinant for \(a\). Applying the finite
product formula to both elements gives equality of the products of slice
masses, with a single threshold for all \(D\). No division by a slice
mass is needed.

## Matching the rectangles

Replace the rectangle of \(a\) by \(K_b\) to get \(c\). By
`GaugeLevel.eventually_volume_withRectangle`, this preserves the finite
volume for sufficiently large \(s\). For the common rectangle \(K_b\),
`IsCovolume.scale_cross` gives
\[
 \frac{t_c}{m_c(K_b)}=\frac{t_b}{m_b(K_b)}
\]
using positivity of its two Haar masses. Multiplying by the equal products
of slice masses for \(c,b\) proves the asserted equality for \(a,b\).
