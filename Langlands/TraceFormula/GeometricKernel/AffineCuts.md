# Integrating a function of finitely many affine inequalities

`AffineCuts` consists of continuous real linear forms $\ell_i$ and
levels $c_i$. The positive set of a point $v$ records exactly the
indices for which $c_i<\ell_i(v)$. The cell for a set $S$ of indices
is the intersection of the open half-spaces for $i\in S$ and the
opposite closed half-spaces for $i\notin S$. Thus cells are convex
and, for finite index type, Borel measurable. Equality at a wall
belongs to the closed side even for a zero form.

This construction allows an alternating sum of cone indicators to be
integrated after cancellation. Give each pattern $S$ an integer
coefficient $w(S)$. Suppose $v\mapsto w(\mathrm{positive}(v))$,
viewed as complex valued, vanishes off a compact set $K$.
`cell_subset_support` puts every cell with nonzero coefficient inside
$K$. For a measure finite on compacts, `integral_eq_volumeSum` proves
integrability and evaluates the integral as
$$
 \sum_{S\,:\,w(S)\ne 0} \mu(\mathrm{cell}(S))\,w(S).
$$
The proof writes the function as a finite sum of constant multiples
of cell indicators. At each point at most one of those terms contributes.
Only finite cell measures enter the sum, including when some original
half-spaces have infinite measure.
