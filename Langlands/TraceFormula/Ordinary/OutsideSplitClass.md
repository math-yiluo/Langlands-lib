# The scalar outside coefficient on split torus classes

This specializes the ordered determinant construction of Arthur,
*A stable trace formula I. General expansions*, §3, (3.7)–(3.10) and the
estimate of Lemma 3.2 to the split diagonal Levi of SL₂ over a number
field. `axisOutside` evaluates `Satake.classValue` on the given family of
classes, with the two ordered radical subgroups from `axisRadicals` at each
Levi space. `axisFinite` uses just the Euler factors at a finite set of
places disjoint from the excluded set. These definitions apply to arbitrary
families in `spectrum K`. The comparison and estimate below concern families
coming from unitary Hecke characters unramified outside the excluded set.

`axisTwist_unitary` uses the unit modulus of a unitary norm power and the
formula for the star of a torus matrix. In `axisTwist_class` multiplying by
that matrix multiplies the torus parameter by the value of the norm power
on a uniformizer. Consequently `axisTranslated_eq` identifies translation
by a real linear form on the axis with twisting the Hecke character by the
unitary norm power at the form's value on `axisWeight`. The away Hecke
character realizes this translation by `realizes_translated`.

The maps of twists and the subgroups defining the radicals are independent
of the base family and agree on restriction of places. After these
identifications, `Satake.classValue_translated` evaluates the scalar on a
twisted family by the determinant coefficient at the twist parameter.
For a point in the orthogonal model of the Levi quotient, projection fixes
that point. Thus `determinant_normalizing` gives `axisOutside_twist`,
identifying the scalar with `normalizingCoefficient` at the point.
`axisOutside_of_realizes` uses uniqueness of the realized family to give
the same formula. `axisOutside_estimate` transfers real analyticity and
integrability with a polynomial denominator from `normalizing_estimate`.

For every real twist, `axisOutside_split` applies `Satake.classValue_split`.
When the excluded set grows from V to T, the original scalar is the Levi
convolution of the scalar on the restricted family and the finite scalar
for the places in T outside V.
