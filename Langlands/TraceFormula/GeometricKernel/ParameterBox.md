# Stable signed integrals on centralizer boxes

The affine flag formula of `ConeIntegral` requires a compact window
containing the support of the signed density. This module gives a family
of windows determined by the logarithmic parameter space alone.

Choose a basis of the finite-dimensional real centralizer parameter
space using `centralizerParameter_finite`. In the resulting coordinates
`parameterBox s m r` is the closed sup norm ball of radius \(r\).
It is compact and convex, increases with \(r\), and eventually contains
any given compact set because its coordinate image is bounded.

For compact \(X\) in the norm-one adelic group, `boxFlags` lists the
incident flags whose open affine regions meet the box for some \(x\in X\)
and some torus section. The regions are independent of section by
`parameterCone_independent`. The lists are finite by `exists_coneLists`
and increase with the box.

`eventually_heightWeight_eq_boxIntegral` chooses the chamber depth from
`parameterDensity_compact_bound`. For each sufficiently deep parameter,
regular point, model and compact \(X\), a single compact set contains all
the signed supports as the section, character and \(x\in X\) vary.
Once the box contains this set, `FlagMeasures.heightWeight_eq_coneIntegral`
applies for every list containing `boxFlags`. The result is zero for a
continuous character nontrivial on the height kernel. Otherwise it is the
alternating sum of the character integrals over the intersections of the
box with the flag regions.

When the character is trivial on the norm-one centralizer,
`eventually_heightWeight_eq_boxVolumes` takes the exact lists and uses
`coneIntegral_one` to replace each integral by the Haar volume of its
region inside the box. The signed sum stabilizes even though individual
volumes may depend on the radius.
