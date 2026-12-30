# Comparing Haar measures in trace coordinates

`Chart.Calibrated c a p m l` means that the ratio of the two Haar
volumes of parametrized balls tends to the ratio of their trace densities
with exponent `p`. The charts have the same parameter dimension and may
lie on subgroups of different ambient groups. `Chart.tube_one_preimage`
identifies these sets with the pullbacks of the tubes for the singleton
at the identity, as used in `LocalRatio`.

For a common additive Haar measure on parameter space, suppose the two
volume coefficients are $x,y>0$. Dividing the limits and cancelling the
positive finite measure of each ball gives the limit $x/y$. Consequently
calibration is equivalent to equality of $x/y$ and the trace-density
ratio. Given `ChartField K p`, strict coordinate products and nonsingular
Gram matrices, `Chart.exists_calibrated` obtains these coefficients and
rescales the source Haar measure by the desired ratio divided by $x/y$.
It assumes second countability, Borel measures and s-finite Haar measures
on the two subgroups.

There are two ways to transport this equality.

* `Chart.Calibrated.of_params` keeps the parameters fixed and changes the
  representations. Suppose the same matrix over a nontrivial commutative
  extension algebra relates the two tangent families up to conjugacy in
  both representations. `RelatedBy.density_ratio` takes the norm, power
  and square root of the cross-product identity for Gram determinants.
  The density ratios are therefore equal whenever the two denominator
  Gram determinants are nonzero. The parametrized sets are unchanged.
* `Chart.Calibrated.change` keeps the two unital multiplicative matrix
  maps fixed and allows any other pair of charts with nonsingular Gram
  matrices. The inverse transitions give equality of dimensions. For a
  transition with differential $L$, `Transition.density` writes the tangent
  matrices as the linear combinations given by the columns of $L$.
  The Gram determinant acquires a factor $(\det L)^2$, so the density
  acquires the factor $\|\det L\|^p$. This agrees with the factor for the
  volume coefficient from `Chart.HasVolumeLimit.change`. Applying this to
  each member of the pair preserves the cross-multiplied equality.
