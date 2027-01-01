# Common Laplace denominators on the zero-height slice

This is a derived criterion for the joint exponent bound of `MaximalExponentCount`.
Fix the induction data, frame, level and parabolic. For a spectral window
$|s|\le R$, `heightZeroProfiles` collects the density-normalized coroot-line
constant terms of all represented discrete eigenrows in that window. The base
points have parabolic height zero. No vanishing on smaller faces is required.

`HasHeightZeroDenominators` asks, for each Iwasawa compactness witness, for
$C\ge 0$ and a natural number $k$ valid for all $R\ge 1$. In each window
there must be one denominator as in `JointLaplaceCount` with logarithmic
bound $CR^k$. Thus the half-line Laplace continuations have no poles outside
a common closed disk. In the disk the denominator clears all poles. It is
analytic on a neighborhood of the doubled disk, equals one at the center
and has modulus at most $\exp(CR^k)$ on the doubled circle.

When there is one relative simple root, `RepresentsEigenrow.profile_at_height_zero`
first projects the base point to the norm-one subgroup. Central invariance
makes this invisible to the constant term. Subtracting the relative split
coordinate gives a point of height zero. Additivity of the split parametrization
and multiplicativity of the density recover the initial profile as a translate
of the new one times a nonzero scalar. `IsRateExpansion.translate` uses polynomial
Taylor translation to keep the rates and preserve the upper bounds on degrees.

`HasHeightZeroDenominators.exponents` applies the simultaneous Jensen count
on the slice and then translates. The sum of the common degree bounds plus
one per rate is at most $CR^k/\log 2$. The argument uses Iwasawa compactness
at the minimal parabolic and maximal compactness for the Levi subgroups.

`canonicalTraceClass_of_heightZeroDenominators` uses the resulting mode bounds
at the maximal parabolics in the higher-rank steps of the discrete trace
criterion. The denominator estimates, smoothness, boundary restriction,
cuspidal height section, cutoff integrability, inducing and coroot radial
identities, and maximal height grid remain hypotheses.
