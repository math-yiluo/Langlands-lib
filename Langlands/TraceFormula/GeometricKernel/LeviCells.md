# Affine cells for rational Levi classes

Fix a regular twisted point with regular model and a section of the
identity component torus. `LeviWall` indexes triples $(I,o,r)$ of a
standard twisted parabolic type, a rational twisted Levi class in the
regular class, and a simple root orbit outside $I$.
`finite_leviWall` uses finiteness of the root system and of the Levi
class sets.

For each class let $t$ be the lift of its corresponding flag.
`leviCuts` uses the $r$-coordinate of `flagLinear` at this flag as
linear form on the centralizer parameter space. The level is the
negative $r$-coordinate of the projection of $H(tx)-p$.
`leviCuts_independent` follows from independence of `flagLinear`
from the section. By `leviCutoff_flagLeviClass` and
`flagHeight_translate`, the class contributes exactly when every one
of its strict inequalities holds. This includes the case of no
inequalities.

`leviCellCoefficient` adds the signs $(-1)^{\mathrm{exponent}(I)}$
for all contributing pairs $(I,o)$ at a given sign pattern.
`regularLeviSum_section` identifies the sum at a centralizer translate
with this integer. Consequently `parameterDensity_one_eq_leviCells`
expresses the density for the trivial character as a function constant
on each cell. `eventually_leviCell_subset` applies
`parameterDensity_compact_bound` to put every cell of nonzero
coefficient inside a common compact set for sufficiently deep $p$.
For fixed $p$ and model this set works for all sections and all $x$ in
a given compact set.
