# Testing orbital convergence on Cartan balls

Write $u_T$ for the characteristic function `TruncationData.truncation` of the
Cartan cutoff on $G=\mathrm{SL}_2(F)$. Let $M$ be the diagonal torus, $Q=G/M$,
and $v$ the orbital volume weight for Lebesgue measure divided by the lattice
step $\ell>0$. The internally derived function `splitBallDensity` on $M\times Q^2$ is

$$
 |D(\gamma)|\,u_T(x_1\gamma x_1^{-1})\,u_T(x_2\gamma x_2^{-1})
 (1+v(x_1^{-1},x_2^{-1})),
$$

where the $x_i$ represent the quotient coordinates. This adds the two positive
densities corresponding to `orbitalProduct` and `volumeOrbital` of `SLTwoVolumeWeight`.
`CartanBounds` requires integrability of this function and of
$u_T(x)u_T(y^{-1}xy)$ on $G_{\rm ell}\times G$ for every real $T$.
`CartanBoundsFamily` uses the height slice for the quotient measure and the
same fields, Haar measures, diagonal normalization and lattice steps as
`SLTwoConvergenceStatement`.

The following deductions explain why these estimates suffice.

* Compactness puts both test supports in a single cutoff set. The test product
  is bounded on the product of supports. Since the volume weight is nonnegative,
  `integrable_densities_of_cartanBounds` bounds both split densities by a constant
  times the displayed function. This argument works for continuous compact tests.
* `convergence_of_cartanBounds` substitutes the slice measure by `eq_sliceMeasure`.
  Fubini gives integrability of the outer orbital integrals. For the constant
  weight this uses `integral_splitDensity_sub`, hence the additional hypothesis
  `UniqueConstantTermStatement` in universes zero. The pointwise integrals follow
  from `integrable_regular_split` and `integrable_elliptic_orbit`. The kernel
  clause follows from `integrable_kernel_and_diagonal`.
* Conversely, the clopen compact cutoff is a locally constant test with trivial
  central character. `cartanBounds_of_convergence` applies the absolute product
  integrability theorem of `SLTwoAbsolute` to two copies of this test and adds
  the split densities. This direction is independent of uniqueness.

These reductions leave the two estimates themselves as hypotheses.
