# From an adelic coboundary to a geometric coboundary

Put \(B=\overline F\otimes_F\mathbb A_F\), and write \(\Delta\) for
extension of geometric points to \(B\). Let \(p:C\to G\) be the map
from the simply connected cover of the derived subgroup of a connected
reductive group over a number field \(F\). `Adelic.geometric_hasse`
takes a locally constant crossed cochain \(c\) in \(C(\overline F)\)
and a point \(X\in G(B)\) satisfying
\[
  \Delta p(c_\sigma)=X\,\sigma(X)^{-1}.
\]
It gives \(g\in G(\overline F)\) with \(p(c_\sigma)=g\,\sigma(g)^{-1}\).
This is the coefficient form of `Adelic.isTrivial_map_cover` for use
in the adelic obstruction of Labesse §IV.2.

## Reduction to finite coefficients

Choose a finite Galois extension carrying the coefficients of \(X\)
by `Elliptic.exists_levelMap_eq`. Enlarge it by the finite Galois
extension whose fixing subgroup acts by right translations preserving
\(c\). Since \(c_1=1\), the cochain vanishes on the resulting fixing
subgroup. `GaloisCocycleFiniteRecovery.value` recovers a crossed
cochain over this common field \(E\). `GaloisCocycle.ofValues` makes it
a scheme cocycle on \(\operatorname{Spec} E\).

The values after refinement to \(\overline F\) recover \(c_\sigma\).
Lift each automorphism of \(E/F\) to the algebraic closure. Compatibility
of the tensor inclusion with both conjugation and the diagonal map, and
its injectivity on points, then give the coboundary equation already over
\(E\otimes_F\mathbb A_F\).

## Local and global trivializations

The values of a cocycle on the finite Galois cover determine it.
Reconstructing the projected cocycle from its values allows
`Elliptic.isTrivial_baseChange_ofValues` to be applied to the adele
projection at every place. Refine to the algebraic closure and use
`Adelic.isTrivial_map_cover`. Evaluating the resulting trivialization
on the identity and the arrow induced by \(\sigma\) gives the claimed
geometric coboundary.
