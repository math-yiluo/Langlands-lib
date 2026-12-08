# Matching spherical insertion at a split place

`CyclicInductionSplitSphericalInsertionStatement` concerns a finite place `v`
of a number field `K` and a finite extension `L/K` in the same universe.
The completed tensor algebra is split into `l + 1` copies of the lower
completion, with the cyclic automorphism acting as the cyclic shift in
these coordinates. The upper rank is `m + 1`, and the lower rank is
`(m + 1) * (l + 1)`. The statement takes the basis of the local algebra
used for restriction of scalars and a unit satisfying the sign equation
for the cyclic induction transfer factor.

For each lower spherical test `φ`, the result gives a finite family of
tuples of spherical tests `α`. Each tuple has one factor at each actual
upper completion. Read the sum of products in the completed tensor
coordinates. It matches `φ` for the trivial determinant weight and the
cyclic induction transfer factor built from the residue-normalized
absolute value. The lower measure gives the integral subgroup mass one.
The upper measure is the product of the integral-normalized measures
on the upper completions. For Satake characters of the lower and upper
algebras, if the lower Euler denominator equals the product of the upper
Euler denominators, the sum of the products of the upper character values
on `α` equals the lower character value on `φ`.

## Proof and provenance

The split chart gives a continuous isomorphism from the upper group to
the standard block Levi. By `splitUpperPlaceCoordinates`, each chart
coordinate composed with the corresponding completion embedding gives
the actual completion projection. The embedding detects integrality, so
the inverse image of the integral points of the Levi is the upper integral
subgroup. For this comparison, test the entries of a matrix and its
inverse. The upper subgroup has mass one by `finiteWeilProductHaar_self`,
so uniqueness of normalized Haar measure identifies the pushforward with
`orbitalDescentLeviHaar`.

`cyclicInductionSplitConstantTermMatching` then gives matching for the
pullback of the normalized ordinary constant term. The topology comparison
for the lower completion identifies this function with the constant term
of the same spherical test in the canonical p-adic model.
`cyclicInductionSplitSphericalExpansion` expresses it as the sum of products
of upper tests and gives the Satake evaluation using exactly those tests.
The ordinary constant-term descent is the split specialization of
Henniart–Herb, *Automorphic Induction for GL(n)* (1995), §7.8, pp. 170–171.
