# A compactly supported sum of facet cutoffs

For a finite family of affine cuts, `core` is the closed convex
intersection $\ell_i(v)\le c_i$ for every $i$.
`facetWeight` is the complex-valued function
$$
  v\longmapsto 1-\#\{i:c_i<\ell_i(v)\}.
$$
This is the elementary form of an alternating cutoff with one top
term and only one lower layer of inequalities.

Assume this weight is zero off a compact set and that $c_i\ge 0$
for all $i$. Then `facetWeight_eq_indicator` identifies the function
pointwise with the indicator of `core`. If a strict inequality holds
at $v$, its linear form is positive there. All strict inequalities at
$v$ persist at $tv$ for $t\ge 1$. Taking $t$ sufficiently large puts
the value of the chosen linear form beyond its bound on the compact
set. The weight then vanishes, so exactly one inequality holds at
$tv$, proving `ncard_positive_le_one` at $v$. The indicator identity
follows, with equality at each wall assigned to the closed side.
Independently of the sign of the levels, `isCompact_core` follows
from closedness and the fact that the weight is one on the core.
