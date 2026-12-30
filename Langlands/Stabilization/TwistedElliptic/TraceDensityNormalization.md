# Simultaneous normalization of adelic Haar measures

`BoxMeasures.exists_normalized` concerns a family of closed subgroups of
the adelic points of an affine group scheme locally of finite type over a
number field. Suppose we have a Haar measure on each subgroup and a
family of one-place Haar measures, related by the box formulas in
[TraceDensityInsertion](TraceDensityInsertion.md). We can keep the
one-place measures fixed and rescale the global measures so that every
`OutsideEquiv` preserving the one-place masses also preserves the outside
masses. As in `BoxMeasures.Scales`, masses are obtained by
`ENNReal.toReal`, which sends an infinite value to zero. The global
measure at a prescribed index stays fixed. This allows simultaneous
normalization for adelic transport with a given base measure.

## Proof

Choose a compact identity neighborhood $C$ in the ambient group. For each
index $x$ and finite set $t$ of places, let $f_x(t)$ be the mass cut out by
$C$ in the subgroup at $x$ trivial at $t$, measured by the outside Haar
measure. Each intersection is a compact identity neighborhood by
closedness, so Haar measure gives it positive finite mass.

Suppose a comparison from $x$ to $y$ outside $s$ preserves one-place
masses. Haar uniqueness supplies an outside scalar $c>0$ in the direction
of source mass divided by target mass. `Scales.eventually_eq` shows
$$f_x(t)=c f_y(t)$$
for all sufficiently large finite sets $t$. Indeed, `Scales.restrict` from
[TraceDensityScalar](TraceDensityScalar.md) keeps the scalar when $s$ is
enlarged to $t$. By `OutsideEquiv.eventually_image` the restricted
comparison eventually identifies the two intersections with $C$.

`normalize_eventually` chooses one index in each equivalence class for
eventual positive proportionality of functions. Multiply each function by
a positive constant to agree eventually with the chosen one, then divide
all these constants by the constant at the prescribed index. If $a_x$ are
the resulting multipliers, positivity gives $a_x c = a_y$ for every
comparison above. The operation `rescaleGlobal` multiplies the global and all
outside measures by one constant and retains each slice measure, as the
box formula shows. Applying it with $a_x$ gives the asserted normalization.
This argument works even when some pairs of indices have no comparison.
