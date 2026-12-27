# The chamber limit of determinant ratios

Arthur, *A stable trace formula I. General expansions*, §3, pp. 42–43,
uses the ordered factor for a parabolic and its opposite at a base point
and at a half shift. `Satake.ChamberRadicals` specifies the corresponding
closed subgroups and their Lie decompositions for each chamber in the Levi
subsystem at every place outside the finite set. The second index takes
the complement among the active reference weights. `Satake.determinantFamily`
uses only `orderedRatio` at the two twists, with the base factor inverted.
The value one assigned outside this chamber set does not enter `cM`.

`Satake.determinantFamily_eq` compares this expression with `Chamber.pairFamily`
for unitary data with compatible opposite factors, simultaneous twists and
injective signed weight vectors. At a point regular for the supplied partial
products, openness of each domain and finiteness of the active weights keep
all the half shifts regular for sufficiently small dual parameters. Thus
`orderedRatio_eq` applies twice. Symmetry of the real inner product identifies
the Riesz functional of the base point with the weight coordinates.

`Satake.determinant_limit` assumes finite order, positive root scales and the
root and Levi hypotheses of `Satake.pair_limit`. On approaching zero off the
walls, the Riesz functional tends to zero. The two chamber sums therefore
agree eventually, and the latter limit theorem identifies their limit with
`Satake.distinct`. The subgroup, twist and partial product hypotheses have
to be established for an application to specific automorphic data.
