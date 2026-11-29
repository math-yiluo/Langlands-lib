# Spectral trace weights under spherical insertions

Fix a finite level and local tests at its places. The remaining places carry units, with the option to insert a finite family of spherical tests. A summand can have its own finite exceptional set for the factored trace identity.

`paddedSphericalTraceWeights` applies that identity at the union of the fixed level, the summand's exceptional set, and the places of the inserted tests. The ratio formula at an inserted place replaces its local trace by the product of the unit trace and the Hecke eigenvalue. The additional unit traces outside the fixed level and the exceptional set are one. Thus the trace with inserted tests equals the original trace with the unit tail times the product of their eigenvalues. The exceptional set can vary with the summand.

`paddedSphericalTrace_eq_zero_of_place` gives vanishing when an exceptional tail place has zero trace for its unit and its spherical test. In particular, a place with no spherical fixed vectors can remove the entire summand from every comparison. `hasSum_restrict_summands` removes such zero terms from a convergent expansion.

This is the finite-product bookkeeping for the spherical variation in the simple trace formula argument of Henniart–Lemaire, II.6.3–6.13.
