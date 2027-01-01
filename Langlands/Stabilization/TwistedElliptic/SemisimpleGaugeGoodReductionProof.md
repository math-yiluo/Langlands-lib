# Good reduction of the local gauge factor

`semisimpleGaugeGoodReduction` proves [the good reduction formula](SemisimpleGaugeGoodReduction.md). For a semisimple group with a rational gauge of dimension $d$, at almost every finite place $v$ there is a semisimple special fibre $H$ of Lie dimension $d$ over a field $k$ of cardinality $q=Nv$ such that

$$
a_v=\frac{\#H(k)}{q^d}.
$$

Choose an [arithmetic reductive model](../../GroupScheme/IntegralModel/ArithmeticReductiveSpreading.md) using generic reductivity spreading. Its [completed special fibres](../../GroupScheme/IntegralModel/ArithmeticSemisimpleFibres.md) are semisimple almost everywhere by openness of the semisimple locus. The [residue field comparison](../../Global/CompletionResidueAdic.md) gives the value of $q$. Independently, compactness and the neighbourhood property of the adelic level identify its [one-place slices](GaugeIntegralSlices.md) with the model integral subgroups almost everywhere.

At these places the [smooth model factor calculation](GaugeModelFactor.md) applies. The numerator of $a_v$ is the local gauge mass of the slice. Its denominator is the additive Haar mass of the **closed** unit ball in the rational tangent coordinates. The gauge normalization makes the mass of a chart image divided by the additive mass of the corresponding **open** ball tend to one. For a uniformizer $\pi$ and all sufficiently large $n$, the open ball of radius $\|\pi\|^n$ corresponds to congruence level $n+1$. Its index in the additive unit ball is $(q^d)^{n+1}$, whereas the congruence subgroup has index $\#H(k)(q^d)^n$ in the slice. Thus the ratio for small balls is $a_v q^d/\#H(k)$, giving the displayed equality on taking the limit. Smoothness and the rational tangent basis identify the dimension in these indices with $d$.
