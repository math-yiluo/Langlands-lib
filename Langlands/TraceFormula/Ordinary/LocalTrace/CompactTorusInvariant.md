# The invariant expansions for a torus compact modulo the central data

`CompactTorus.Model` is a `LeviSystem` over a field \(F\) whose ambient
connected reductive group is a torus. Its points are the rational points
of this group scheme. `pointGroup` uses commutativity of a torus, and
`pointTopology` is the rational point topology. For a locally compact
Hausdorff field with continuous ring operations, the points form a locally
compact topological group. Affineness and local finite type follow from
reductivity. The Lean instances for these constructions are local to the
module.

Let \(Z\) be a closed subgroup of the points such that \(Q=G(F)/Z\) is
compact, and let \(\zeta\) be a continuous unitary character of \(Z\).
Use weakly regular left invariant probability measure \(\mu\) on the
Borel space of \(Q\). The same quotient and measure serve for the outer
kernel integral. In the central local formula this choice applies directly
when \(A_G(F)\subseteq Z\). The proof of `distribution_eq` in
`CompactCentralTrace` also permits an arbitrary outer quotient with
probability measure.

For a pair of continuous inverse-equivariant tests \(f,g\), the two sides
of Arthur, *A stable trace formula III*, §6, (6.1) and (6.2), are

\[
   \int_Q f(x)\overline{g(x)}\,d\mu(xZ)
   \quad\text{and}\quad
   \int_{\{\tau\in\widehat{G(F)}:\tau|_Z=\zeta\}}
          \tau(f)\overline{\tau(g)}\,d\#(\tau).
\]

`Model.invariantExpansions` proves that each side equals the same
recursively defined invariant distribution. `Model.schwartz` gives the
equality on two `CentralSchwartz` tests when the point group admits a
compact open subgroup. The weights of that space may be arbitrary since
only continuity and the transformation law enter this calculation.

## How the Levi and spectral data specialize

Commutativity makes the centralizer of the maximal split torus the full
group. Every semistandard Levi contains this centralizer, so `levi_eq`
identifies every index with the ambient one. The rank used in `tests` is
the integral rank of the cocharacter lattice of the maximal split torus.
Only its difference with itself enters the sign. The coefficient is one
by `Tests.coeff_self`. There are no proper lifts, and `invariant_eq_J`
computes the subtraction directly.

Every element is strongly regular elliptic for the torus, with trivial
conjugacy class and discriminant one. Hence `geometry` uses \(Q\) and the
diagonal product. The relative truncation space is zero. `truncationData`
uses the whole torus as minimal Levi, the zero height and the identity
Weyl operator. The calculation works for any subgroup \(K\), since the
identity is the only compact factor needed. `tests` uses
`localDistribution` with the zero lattice, empty simple roots and
regularity parameter one. The zero dimensional branch evaluates at zero.

`spectrum` uses the continuous unitary characters restricting to \(\zeta\),
with the full power set as measurable space. For the torus, induction is
from the group itself. The Weyl and R-groups are trivial and the relative
space for the moving determinant is zero. `rData` and `index_one` compute
the coefficient of Arthur, *On elliptic tempered characters*, (3.2).
Taking the twisting group to be zero models the absence of continuous
unramified parameters at fixed central character for compact \(Q\).
With the trivial extension of the trivial R-group, each centralizer and
stabilizer has order one. In (3.5) a unit point mass on the twisting
group therefore contributes a unit mass at each parameter.
`index_normalization` and `measure_normalization` verify both formulas
for `spectrum`. This is the character model of the torus case. The file
does not prove an equivalence with a separate representation category.

## Proof of the formulas

`geometricExpansion` reduces (6.3) to the rank zero calculation in
`CompactCentralTrace` after collapsing the finite sum. `spectralExpansion`
does the same for (6.4) and applies `integral_spectral`. The compact
quotient and the absolutely summable character series give
`geometricIntegrable` and `spectralIntegrable`. The diagonal character
is the trace by definition, so `canonical` follows since no proper Levi
exists. Applying the two invariantization theorems of `LocalTrace.Invariant`
gives the asserted equalities.
