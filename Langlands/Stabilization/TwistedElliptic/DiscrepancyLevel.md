# Finite Galois levels for cochains with prescribed discrepancy

`DiscrepancyCount.of_finiteCount` reduces `SpecialDiscrepancyCountStatement`
from `SpecialMeasureReduction` to `DiscrepancyCount.FiniteCountStatement`.
This is an internal arithmetic reduction. It uses the full cochain condition
and requires no ambient trivialization or measure comparison.

The finite statement concerns a connected reductive group \(I/F\), a finite
Galois extension \(E/F\) of number fields and a family of cochains \(x_i\)
on \(\operatorname{Gal}(E/F)\) with values in \(I(A)\), where
\(A=E\otimes_F\mathbb A_F\). Write
\[
  \delta x_i(s,r)=x_i(s)\,s(x_i(r))\,x_i(sr)^{-1}.
\]
For every \(F\)-algebra map \(p:A\to S\) and \(z\in I(S)\) the hypothesis is
\[
  p_*(\delta x_j(s,r))\,z=z\,p_*(\delta x_i(s,r)).
\]
This combines equality of the defects and their centrality after every
scalar extension. The conclusion is countability of the range of any
function on the index set invariant under a change of cochain by one
element of \(I(A)\).

## Covering the cochain set

The geometric points of the quasi-split group are countable by
`Endoscopy.Rigid.Global.countable_geometricPoints`. Every locally constant
function from the absolute Galois group into this set factors through a
finite Galois quotient by `exists_finiteGalois_rightInvariant`. There are
countably many levels by `WeilTower.countable_levels`, and at each level
only finitely many arguments. Thus the possible witnesses \(b\) satisfying
local constancy, `D.Descent q b` and membership in `L.centerJ q` form a
countable set.

Fix such a witness and write \(B_\sigma\) for `P.constantPoint` applied to
\(b_\sigma\). The coset condition gives
\(c_\sigma=B_\sigma i(m_\sigma)\), where \(i:I\to H\) is the stabilizer
inclusion. Its injectivity on points implies local constancy of \(m\) from
that of \(B^{-1}c\). By `Adelic.factor_cochain`, one finite Galois level
works for both the arguments and the tensor coefficients of \(m\). The set
`slice E P D b` keeps `P.Cochain D c` and requires such a factorization
for this fixed \(b,E\). These sets cover all the cochains in the conclusion.

## Defects and changes on a fixed slice

Let \(d_{\sigma,\tau}\) be the image of the prescribed defect of `D.u`.
`enlargementCentre` places \(d_{\sigma,\tau}\) in the center of \(H\)
and \(B_\sigma\) in the centralizer of the image of \(I\). Pullback gives
the same centralizer condition for \(\sigma(B_\tau)\). Commuting this
factor past \(i(m_\sigma)\) in the cochain equation gives
\[
  i(\delta m(\sigma,\tau))=
   (B_\sigma\,\sigma(B_\tau))^{-1}d_{\sigma,\tau}B_{\sigma\tau}.
\]
The right side centralizes the image of \(I\) on every test scheme and
depends only on the fixed data. Since \(i\) is a monomorphism, the defect
itself is in the scheme center of \(I\).

Choose a finite-level cochain for each member of the slice. Lift \(s,r\)
to absolute Galois elements. Compatibility of the level map with Galois
conjugation identifies the images of their defects by the displayed
formula. Injectivity on points gives equality already over \(A\).
To descend centrality, put \(B=\overline F\otimes_F\mathbb A_F\). For
\(p:A\to S\) and \(z\in I(S)\), first compare the defect and \(z\) over
\(A\otimes_F S\), using the two tensor factors. They commute after mapping
to \(B\otimes_F S\), by centrality over \(B\). Flatness over \(F\) makes
this ring map injective, and affineness gives injectivity on points.
Specializing by \(a\otimes s'\mapsto p(a)s'\) proves the required relation.

Finally, a single \(z\in I(A)\) changing the finite-level cochain maps
to a single stabilizer point \(j\) changing the original cochain at every
\(\sigma\), since \(j\) commutes with each \(B_\sigma\). The two
`P.cochainClass` sets agree by composing a further change \(k\) with
\(j^{-1}\) or \(j\) in the respective inclusions. Applying the finite
statement to the class function on the slice gives a countable image.
The countable union over \(b\) and \(E\) proves the reduction.
