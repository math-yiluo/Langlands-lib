# Adelic isolation of rational twisted orbits

For a twisted inner form \(D\) over a number field, `specialLocus D` consists of adelic points admitting a special prenorm locally everywhere for some stable model, torus resolution and enlargement. Neither ellipticity nor a bound on the model enters this set.

`geometric_of_mem_closure` shows that if the diagonal image of a quasi-semisimple rational point \(p\) belongs to the closure of this set, then its geometric orbit contains a special point. In particular `isolation_one` gives one adelic neighbourhood of the identity excluding every such endpoint whenever the identity is quasi-semisimple and its orbit misses the special locus. It makes no assertion about the existence of a compatible global prenorm on orbits meeting the special locus.

## Proof

`isolate_constant` considers a tensor in \(E\otimes_F A\) specialized along a family of maps \(A\to\mathbb A_F\) continuous in each evaluation. If the specialization at a point equals \(a\otimes 1\), some neighbourhood of that point has the following property. Any specialization there equal to \(b\otimes 1\) has \(b=a\). Indeed, the tensor involves finitely many coordinates in a basis of \(E/F\). Each projected specialization varies continuously, and each projected constant is a principal adèle. Apply discreteness of the principal adèles in each of those finitely many coordinates.

Apply this argument to the finite separating family in `twistedOrbitSeparation`, evaluated at the universal chart image from `SpecialUniversal`. At the diagonal point each value is a constant tensor with coefficient the corresponding invariant of the chart image of \(p\). On an adelic point of `specialLocus`, `SpecialSupport.value_eq` expresses the value as a constant tensor with coefficient the invariant of its special point. Membership in the closure supplies a point of `specialLocus` in the common neighbourhood. Its invariants therefore agree with those of the rational point. Both chart points preserve Borel pairs, by transport for the rational point and by definition for the special point. Separation gives geometric twisted conjugacy.

This is an internal application of the finite-coordinate computation of `SpecialValues` and the separation argument of `SpecialGeometric` to a single rational orbit. It allows a support test for expansions using special points.
