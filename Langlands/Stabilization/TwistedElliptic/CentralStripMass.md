# Logarithmic strips from a character sublattice

`StripChart.mass_translated` computes the mass of a strip cut out by a
basis of a finite-index subgroup $N$ of the rational characters of a
connected reductive group. Take a measure of covolume $t$ and intersect
the rational fundamental domain with the conditions
$0\leq \log |b_j(g)|+w_j<1$ for every basis vector $b_j$ of $N$. Its
mass is $t/[X:N]$, where $X$ is the full rational character lattice.
The shifts $w_j$ are arbitrary. This extends the chart argument of
`StripCovolume` to the restrictions of characters in a central extension.

First, the character lattice is free and its torsion subgroup has order
one. Hence the covolume condition for a basis of $X$ gives strip mass
$t$. For a measurable set of logarithmic coordinates, `mass_coords`
expresses the given Haar measure as a chart measure and integrates the
fibres of the rational fundamental domain. By `StripChart.measure_fibre`
all these fibres have the same mass. Evaluating on a basis strip by
`StripChart.chartMeasure_strip` identifies it with $t$.

The coefficient map of the chart gives an integral basis of $X$ since
the torsion is trivial. Finite index makes the ranks of $N$ and $X$
equal. In chart coordinates the conditions are the preimage of a
translated unit box by the transpose of the basis matrix for the
inclusion. `AddSubgroup.index_eq_natAbs_det` identifies its absolute
determinant with $[X:N]$. Linear change of variables gives volume
$1/[X:N]$, including in rank zero. Multiplying by the fibre mass gives
the formula.
