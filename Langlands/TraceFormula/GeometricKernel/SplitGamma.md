# The translated Gamma factor in relative split coordinates

`Ordinary.Truncation.Data` supplies the minimal torus and the compact
subgroup. The based action in this module may be twisted. Write \(J\) for
a set of simple-root orbits, \(u\) for ordinary relative coroot coordinates
and \(v_J(u)\) for the corresponding `splitHeight`. This linear map is
`StandardParabolicFamily.relativeSplitVector` for the associated connected
index. With \(k\) in the compact subgroup and \(z\) the translating element,
`splitGamma` is

\[
   \Gamma_J^G(v_J(u)-t,-H_0(kz)).
\]

This is the height calculation in Labesse and Waldspurger, *La formule des
traces tordue d'après le Friday Morning Seminar*, section “Action de la
conjugaison”, proof of the proposition on conjugation. The precise
invariance needed for a general parabolic concerns projected heights.

* `project_height_levi_mul` uses the comparison of parabolic character
  spaces. Left multiplication by an intrinsic norm-one Levi element adds
  zero to the parabolic height. Thus the change in minimal height belongs
  to the Levi coroot span, killed by the orbit projection.
* The relative split point adds its own minimal height. Consequently
  `project_height_split_mul` identifies the projected height of
  \(a(u)mx\) with that of the vector \(v_J(u)+H_0(x)\).
* Taking \(x=k\) and \(x=kz\) gives `shiftGamma_split` by `gamma_congr`,
  since \(H_0(k)=0\). `weightedProfile_eq_mul_splitGamma` separates
  the weighted relative diagonal from this cutoff pointwise. It needs no
  integrability or support assumptions on the test.

`measurable_splitGamma` pulls back `measurable_shiftGamma` along the
continuous map \((u,k)\mapsto a(u)k\). Each factor is the difference of
two indicators, so `norm_splitGamma_le_one` bounds the absolute value by
one. `splitGamma_projected_bound` combines `bounded_displacementSize` and
`gamma_projected_bound`. On the nonzero set, each orbit coordinate outside
\(J\) of the projection of \(v_J(u)-t\) is bounded uniformly in \(t,k\)
and in \(z\) on a given compact set. The estimate is on the quotient by
the kernel of the projection. In particular it gives no bound along
split directions invisible to all the orbit coordinates.
