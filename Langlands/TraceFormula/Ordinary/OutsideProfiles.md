# Compact profiles for scalar transforms

This module derives a uniform finiteness criterion for the discrete classes
paired with outside factors in the spectral expansion of Arthur, *A stable
trace formula I*, §3. It uses the selected spaces `TraceTerm.profileSpace`
from `FiniteProfiles`. Uniformity is useful when the test is integrated over
unitary twists, since a different finite set at every parameter would not
control the union.

For a left invariant measure and a complex multiplicative function $χ$ on a
group, `scalar_translate` computes the effect of left translation on the
scalar integral of $fχ$. Suppose this product is integrable and its integral
is nonzero. If all functions $k\mapsto f(j(k)^{-1}y)$ lie in a common
finite-dimensional space $E$, then $k\mapsto χ(j(k))$ lies in $E$ as well
(`scalar_profile`). Indeed `exists_interpolation` reconstructs the former
functions from finitely many evaluations. Integrating the interpolation
formula against $χ$, using left invariance for each evaluation and cancelling
the nonzero integral gives the same interpolation for the latter function.

For a trace term on the norm-one adelic group, a selection of classes and a
Hecke bound, `profileClasses` takes the classes of isotypic parts that meet
the selected profile space in a nonzero vector. Under `TraceTerm.FiniteProfiles`
this set is finite. Choosing one such vector per part gives an orthogonal
family and hence a linearly independent family in a finite-dimensional space.

`mem_profileClasses` applies to a selected class occurring in the term when
its action on the norm-one group is scalar. The scalar must be given by the
restriction of an adelic character trivial on the given finite level, with
restriction to the infinite compact in the prescribed coefficient space.
The proof transfers the scalar formula by unitary equivalence to the pointed
irreducible copy. Its unit vector meets the compact profile conditions because
both compact images lie in the norm-one group. This criterion leaves
finite-dimensionality of the profile spaces as a separate hypothesis.
