# Spherical characters of the split one-dimensional torus

`OutsideRatios.SplitDual.spectrum` provides the local Hecke data for the
split Levi in the rank-one calculation of the outside factors in Arthur,
*A stable trace formula I. General expansions*, §3, (3.7)–(3.10).
The group scheme used here is `GroupScheme.splitTorus` with one coordinate.
The convention on the original side is $a\mapsto\operatorname{diag}(a,a^{-1})$
in $\mathrm{SL}_2$. The dual coordinate is the ratio of diagonal entries of
a representative in $\mathrm{GL}_2$, as in `OutsideSplitDual`.

`lift` puts the diagonal matrix $D(t)$ over Frobenius.
`BaseChange.isSemisimple_toLin'_diagonal` gives semisimplicity, including
when diagonal entries coincide. Every lift has such a matrix coordinate
by the product definition of `levi`. Dual conjugation acts trivially and
the diagonal parametrization is injective, giving `parameter` from
$\mathbb C^\times$ to the Frobenius classes.

At each finite place, `coordinate` specializes the topological results of
`GroupScheme.Torus.SplitPointTopology`. It identifies local points with
$K_v^\times$. `level` is the preimage of the integral units. Openness and
compactness follow from the corresponding properties of the integer ring.
For the class of $t$ the double-coset eigenvalue `eigen` at $x$ is
$t^{\operatorname{ord}_v(x)}$, with the order of a uniformizer equal to one.
The order vanishes on the level by `HeckeDivisor.ord_eq_neg_unitsExponent`
and the valuation criterion for integral units. Since the group commutes,
each double coset consists of one right-level orbit. Every transversal
has one member, on which the character has the value at $x$. The same
character therefore witnesses `IsSphericalCharacter` under the normalization
that the level has volume one. Evaluation at a uniformizer separates the
classes. The twist and central cocycle are trivial, with no excluded finite
places in the spectrum itself.

The module constructs local Hecke data. It makes no assertion about which
families occur in the automorphic spectrum.
