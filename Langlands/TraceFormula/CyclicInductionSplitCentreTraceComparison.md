# Split-centre cyclic induction trace comparison

`CyclicInductionSplitCentreTraceComparisonStatement` specializes
`CyclicRegularInductionAtNonsplitPlacesSplitCentreTraceIdentityStatement` to number
fields in a common universe. The two representation universes are independent.
The inputs include the local spherical fundamental lemma, supercuspidal matching
with vanishing constant terms, and the generic unitary nonvanishing lift.

Let \(E/F\) be cyclic of prime degree \(\ell\), unramified at infinity, with one
place \(w_i\) above each of two distinct finite places \(v_i\). Both adele
quotients are compact. The inducing cuspidal realization is trivial on the
positive split centre. At \(w_0\) it has a supercuspidal component whose
isomorphism class is distinct from the classes in the nontrivial conjugate
presentations. At \(w_1\) the inducing local component is irreducible and
admissible.

The conclusion at \(v_1\) gives a continuous character with norm kernel, a local
basis, and a nonzero transfer scalar with the prescribed sign. For each pair
of Haar measures, it supplies a finite family of weak inductions with
intertwiners and coefficients. On regular elliptic matched pairs, the
coefficient-weighted twisted trace sum equals a nonzero scalar times the sum
of ordinary traces of the inducing local component over the cyclic orbit.

## Proof

The adelic norm character supplies the determinant weight, its finite
components, and the transfer parameters. Fixed smooth matched tests at infinity
and fixed finite tests away from \(v_1\) isolate the cuspidal expansions. The
tests at \(v_0\) have vanishing constant terms on both sides. A matching pair
at \(v_1\) is inserted into the finite tensor with its original upper local
test. The spherical matching sums allow arbitrary Hecke insertions outside
the fixed level.

The split-centre factored spectral comparison gives two `HasSum` identities.
Padding by the normalized unit test on a spherical factor evaluates to one on
the upper spectrum. On each side the product splits into the trace at \(v_1\)
and a fixed coefficient from the other places. Transport through the place
group coordinates identifies the lower local determinant covariance and its
twisted trace.

The upper away coefficients on the selected orbit have a common nonzero
complex factor times positive real weights. Their sum is therefore nonzero.
The local orbit trace is constant on the matched pairs. The numerical
Euler-polynomial comparison and bounded Hecke characters then extract the
inducing fibre from the two spectral sums. The local comparison is transported
from the normalized finite Haar measures to the supplied measures, and the
cuspidal trace assembly yields the claimed identity.

The trace comparison follows the role of the two nonsplit places and the
separation of the spectra in Henniart and Herb, *Automorphic Induction for
GL(n) (over Local Non-Archimedean Fields)*, Duke Mathematical Journal 78
(1995), 131–192, §§7.7 and 8.10–8.13. The Lean proof uses the split-centre
factored spectral comparison and cofinite numerical Euler polynomials to
express that separation.
