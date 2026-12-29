# Galois conjugation on the covering groups

`TestIso.Conjugates` expresses an inner Galois discrepancy by comparing
two evaluations of a geometric isomorphism on a test scheme. Its structure
map to the geometric adeles changes by the Galois substitution. The element
$d$ which conjugates one value to the other is pulled back from the
geometric adeles. `Conjugates.wide` gives the Galois formula on adelic
points by pulling back along the substitution itself.

The purpose of `Conjugates.lift` is to compare Galois discrepancies on
the covering groups in the rational prenorm comparison of Labesse,
*Stable twisted trace formula, elliptic terms*, IV.2.1, p. 513. Suppose
an isomorphism on tests intertwines the maps from two covering groups to
their respective groups. Take a proposed conjugator $l$ on the target
cover. The target projection may be followed by a further morphism $j$.
If the images of $d$ and $l$ differ by an element centralizing the image
of the target cover, the projected conjugations agree on every test.

Assume that the composite target projection has central kernel and the
source cover is semisimple. For each test point use
`relativeSemisimpleFppfPerfect` to work on a cover where the point lies
in the commutator subgroup. The two homomorphisms there differ pointwise
by a central element. They agree on the commutator subgroup by
`SL2CentralExtension.eq_on_commutator_of_centralDifference`. Equality
then descends to the original test. This also allows the stable cover to
be treated when its image has a nontrivial centralizer.
