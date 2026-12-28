# Matching for arbitrary central enlargements

`TorusResolution.Alignment.TestMaps.matching` constructs the relation of
`RationalMatching` from the data of `RationalTestMaps`. This separates the
use of auxiliary central tori from the geometric maps for the original
pair in Labesse IV.2.1. The construction assumes the given `TestMaps`
and works for every choice of both enlargements.

The relation is `TestIso.Matches` evaluated at the identity of the
geometric adelic test scheme. Its product, inverse and Galois laws
are the corresponding laws of matching, with `translated` identifying
the conjugating point. The ambient cover square matches the images of
cover points. `exists_match` gives matches of torus points, which are
toral by the torus square. The quotient square gives the required
quotient coordinate. Membership in the stable subgroup transfers as well,
so a match of a stable toral point belongs to the intersection defining
the stable torus.

To compare the actions, apply `Matches.lifted` to a witness for each lifted
conjugation and use uniqueness in the target. For the ambient action the
residual subgroup is the center. For the stable action use the composite
of the lift and ambient cover squares, and the centralizer of the enlarged
stable subgroup.

Finally, let $Y$ match a point presenting the source coset. For any local
section $a$ the test for coset membership becomes membership of
$h\psi(a)h^{-1}Y^{-1}$ in the enlarged stable subgroup, with $h=i(k)w$.
The factor $i(k)$ on the left belongs to this subgroup, so it can be
removed. This gives exactly the test for `Corresponds` with $w$ and $Yh$.
