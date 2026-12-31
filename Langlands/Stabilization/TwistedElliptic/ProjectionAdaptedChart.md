# Trace charts adapted to a kernel parametrization

`Chart.Adaptation` is a change of parameters for a trace chart `c` on a
subgroup. It expresses new coordinates as products
\(g(w)c(t(v))\), with a specified family \(g\) through the identity and
a linear transverse map \(t\). The input vector is separated into \((w,v)\)
by `splitParameters`. The change to the original chart is required only
near zero, where it has an invertible strict differential. This gives
product coordinates of the form used in `hasSlice_tubes`.

## Construction

Suppose the matrix map of `c` preserves multiplication and identity, and
the chart Gram determinant is nonzero. Assume the group is topological,
the normed field is complete, \(g\) is continuous at zero and its matrix
map has an injective strict differential there. `Chart.exists_adaptation`
constructs an adaptation for some transverse dimension.

First `Chart.kernel_coordinates` uses the local matrix retraction of
`TraceDensityDifferential` to express \(g\) in chart coordinates near zero.
Continuity puts the family in the neighborhood on which the retraction
inverts the chart. The chain rule and uniqueness of derivatives show that
the resulting linear map \(L\) followed by the matrix differential of `c`
gives the prescribed differential of \(g\), so \(L\) is injective.
Choose a vector space complement to its range and a basis of the complement.
This gives an equivalence \((w,v)\mapsto Lw+t(v)\) by addition in the two
summands. Strict differentiability of multiplication in chart coordinates
(`Chart.hasStrictProduct`) makes this equivalence, after splitting the
variables, the strict differential of the desired change of parameters.

## Using the change of parameters

`Adaptation.open_param` applies the strict inverse function theorem and
restricts to a ball where the transition formula holds and takes values in
the domain of the original chart. Composing open embeddings gives a chart
on that ball. `Adaptation.exists_chart` uses this same parametrization for
any matrix chart on the subgroup with the original parameter map. The
strict chain rule gives its differential by composition with the change
of basis. This allows simultaneous use with a representation pulled back
from a quotient, whose own Gram determinant may vanish.
