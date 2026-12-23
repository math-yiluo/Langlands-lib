# From global classes to the spectral measure

The source is Arthur, *A stable trace formula I. General expansions and
asymptotic formulae*, §3, pp. 45–46 and 48–49. The regrouping after the
splitting formula uses (3.11) and the regular form of (3.12) to turn
integrals on the inducing orbits into integrals on the unitary classes.
Here the variable test $f$ is a scalar function of a representation of
$N$, as obtained for example by fixing a Hecke test in a character.

`GlobalLabels.orbitEquiv` identifies the pairs of a local discrete class
and a member of its global fibre with the spherical global classes. For
$M\subseteq N$, `orbitTerm` is the discrete coefficient of one such global
class times the outside factor and the value of $f$ on the chosen induced
branch. `OrbitEstimate` assumes measurability of the final weighted
function and the tests on the branches, countability of the spherical
families, the regular restriction description almost everywhere, and
rapid decay of each test in the imaginary vector coordinates. Its
absolute estimate is summability over the pairs of the integrals of the
norms of the individual `orbitTerm` functions. This is an assumption on
the series before collecting the coefficients.

`term_integrable` applies the individual outside-factor estimate.
`orbit_ae` uses almost-everywhere irreducibility and Weyl cancellation to
identify the multiset evaluation of $a^N f$ with the sum on each fibre.
`fibre` obtains integrability and interchange by the absolute estimate.
For `integrable`, the integral of the norm of a sum is bounded by the
sum of the integrals of norms via the extended nonnegative integral.
Summing these bounds over local classes verifies the integrability
criterion for the measure in (3.11).

`integral` uses the Bochner formula for that measure and absolute
summability to flatten the two sums. `integral_spherical` then gives the
formula with a single sum over the original spherical global classes for
each Levi. The generic restriction and decay results themselves, and the
absolute estimate for a given character family, are separate inputs.
