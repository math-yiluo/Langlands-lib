# The truncated distribution on the split diagonal torus

This construction applies `Kernel` to the split diagonal Levi $D$ of
$\mathrm{SL}_2(F)$, viewed as a group in its own right. Use the field,
uniformizer, central subgroup $i(Z)$, character $\zeta$, and Schwartz
tests $f,g$ of `SLTwoDiagonalTrace`. Write $dm$ for the quotient measure
of `SLTwoDiagonalMeasure`, using a weakly regular left invariant probability
$\mu$ on $U/Z$ for the norm-one units $U$.

`truncationData` uses the embedded compact open subgroup $i(U)$. Every
compact subgroup of $D$ lies in this subgroup by `le_compactUnits`. Indeed,
its image in the discrete order coordinate is finite, whereas an element
of nonzero order would give infinitely many different orders of its
integer powers. The minimal Levi is $D$, the Weyl group is trivial and the
relative truncation space is zero. Hence the truncation is one at every
point. Since $D$ is split, the outer quotient by the split centre is the
quotient by the whole group. We give it unit mass at its only point.
`distribution` takes `localDistribution` with these choices, the zero
lattice and the empty family of roots.

On the diagonal of the kernel, commutativity of diagonal matrices gives
\[
 f(xu)\overline{g(ux)}=f(xu)\overline{g(xu)}.
\]
`diagonal_integrand` descends this equality. Left translation on $D/i(Z)$
preserves $dm$, so `integrable_kernel` follows from integrability of the
orbital product and `kernel_eq` shows that the diagonal kernel is constant.
This gives integrability in the outer variable and `distribution_eq`,
\[
 J_D(f,g)=\int_{D/i(Z)} f(x)\overline{g(x)}\,dm(x).
\]

For closed $Z$ and continuous $\zeta$, `distribution_spectral` identifies
this number with the integral of `spectral` over the Borel space of pairs
$(\tau,z)$ from `SLTwoDiagonalTrace` and proves integrability. Here
`LatticeTorus.orbitMeasure` uses left invariant probability on the twisting
circle. The proof replaces the geometric integral by its compact slices,
uses `spectral_eq` for the character product and applies the integral
identity from `LatticeTorusOrbits`. The formulas concern the torus alone,
without proper-parabolic corrections from an ambient group.
