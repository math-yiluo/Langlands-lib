# Haar measure on an adelic inner form

Labesse (2001), §3.3, p. 428, specifies the measure of an orbit by
dividing by the measure transported to the stabilizer from its inner form
at the base point. Labesse (2004), §V.2, p. 524, uses this convention for
the integral over the homogeneous space. This module gives a criterion
for that transport in a connected enlargement \(A\subset H\).

For a geometric adelic representative \(x\) with invariant coset,
`AdelicPair.stab` is the subgroup of \(H(\mathbb A_F)\) cut out by
\(xgx^{-1}\in A(\overline F\otimes_F\mathbb A_F)\).
`mem_stab` unfolds this condition. The measure lives on this subgroup.
`push` views it on the ambient group for comparing different subgroups.

## Local comparison

Here is the motivation for the local test in `TraceDensity.Agrees`.
In a faithful matrix representation use the pairing
\((X,Y)\mapsto\operatorname{tr}(XY)\) on tangent matrices. It is invariant
under conjugation even over a splitting field. On a basis \(X_i\) the
corresponding density is
\[
  |\det(\operatorname{tr}(X_i X_j))|_v^{1/2}.
\]
A change of basis by \(D\) multiplies the Gram determinant by
\((\det D)^2\), giving precisely the Jacobian after taking the square root.
Consequently one can compare densities without choosing a sign for a
volume form on an inner twist. This is a derived way of specifying the
relative scale in the differential form convention of Labesse (2001),
§1.2, pp. 409–410. The Artin factors are common to inner forms.

`Chart` uses an open embedding on a ball at zero into the one-place
subgroup, sending zero to the identity. It requires strict derivatives
at zero of all matrix entries. Their values on the standard basis
give the \(X_i\). `density_pos` proves positivity for a nonsingular Gram
matrix. `Compare` uses the usual absolute value with multiplicity two
at a complex place and one at every other place.

## Global conditions

`IsTransport` requires the following properties of a family of two-sided
Haar measures.

* At \(x=1\) the measure is induced by the connected Tamagawa measure of
  \(A\).
* Replacing the coset \(Ax\) by \(Axg\) transports its measure by
  \(a\mapsto g^{-1}ag\).
* If two stabilizers agree away from a place, take any closed matrix
  embedding of \(H\) and any compact neighborhood of the identity in
  their common subgroup away from that place. There must be charts of
  equal dimension with nonsingular Gram matrices such that the ratio
  of volumes of their shrinking balls, each thickened by the given
  neighborhood, tends to the ratio of the two densities.

`AdelicTransportStatement` asks for closedness of all these stabilizers
and existence and uniqueness of such a family for each connected
enlargement of a quasi-semisimple stable pair. The motivation for the
one-place condition is that the connected stabilizer permits a change
of representative into the base orbit at almost all places.
