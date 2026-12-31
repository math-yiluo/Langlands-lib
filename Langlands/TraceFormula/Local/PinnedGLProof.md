# The pinned twist on two-dimensional matrices

`pinnedGL` proves `PinnedGLStatement`. First `points_twist` transports
the automorphism through `points`. Compatibility of the matrix realization
with the contragredient gives the inverse transpose, and the inner
automorphism then conjugates by \(J\).

The four entries in `congr_J` give
\[
 gJg^{\mathsf T} = (\det g)J.
\]
For invertible \(g\), multiply by \((g^{-1})^{\mathsf T}\) and \(J^{-1}\)
on the right and divide by the determinant. This is the calculation in
`twist_val`, giving \(\theta(g)=(\det g)^{-1}g\). Zero entries stay zero,
which proves preservation of the upper triangular and diagonal subgroups.
Every `upper F b` has determinant one, so its rational point is fixed.

`conj_one` multiplies the formula by \(g^{-1}\) on the left and uses
`centralPoint_val` to identify the result with the scalar point of
\((\det g)^{-1}\). Its first diagonal entry is one precisely when the
determinant is one. By `congr_J` this determinant condition also implies
\(gJg^{\mathsf T}=J\), and the upper right entry gives the converse.
These are calculations of the full rational stabilizer.

For the density, the character hypothesis selects the descent branch of
`weightedOrbit`. Evaluating on the class represented by \(x\), using the
given equality `D.point 1 = 1` in the orbit argument and applying `conj_one`
gives the stated test value. The character and quotient weight factors
are unchanged. This last step applies to supplied compatible heights and
neutral centralizer data.
