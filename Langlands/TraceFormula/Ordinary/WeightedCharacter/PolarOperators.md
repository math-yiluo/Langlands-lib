# Normalizing a pair of rational operators on a parameter line

`PolarOperatorsStatement` is a criterion for the unitary normalization
used in Arthur, *Intertwining operators and residues I. Weighted
characters* (1989), §2, Theorem 2.1, pp. 28–29, and the comparison in
*Canonical normalization of weighted characters and a transfer
conjecture* (1998), §2, pp. 5–8. The hypotheses are modeled on the
common clearing and norm formulas in the Plancherel modules
`DynamicCommonLeviPairPoleData` and `DynamicCommonLeviPairNormIdentity`.
The criterion is stated for normed compact models and makes the
required properties along the chosen line explicit.

Let \(\chi\) be a complex parameter line of unramified characters
along which each group element has entire evaluation. For regular
functions \(q,n,d\) write \(\mu(z)=n(\chi(z))/d(\chi(z))\), as in
`lineFraction`. Suppress \(\chi\) in evaluations below. Assume
\(q^2\mid n\) in the regular function algebra (`SquareClearing`).
On the whole imaginary axis require \(d\ne 0\), \(\mu\) real and
nonnegative, and \(|q|^2|d|\le C|n|\).

On a dense set \(D\) of real \(t\) with \(n(it)\ne 0\), let
\(J_t:V\to W\) and \(J'_t:W\to V\) be linear maps of complex normed
spaces. `ClearedLine` requires a polynomial operator \(N\) and a
regular function \(b\) nonzero on the imaginary axis such that
\(N(it)=b(it)q(it)J_t\) on \(D\). Impose the same condition for
\(J'\) with its own numerator and denominator. For every \(t\in D\)
assume the two identities
\[
 |\mu(it)|\,\|J_t z\|^2=\|z\|^2,\qquad
 \mu(it) J_t J'_t w = w .
\]

`HasPolarOperators` gives opposite meromorphic factors \(r,s\) as
in `IsOppositePair`. At every imaginary point where \(\mu\ne 0\)
they are `RegularFactors` in the translated coordinate, with
\(\mu=(rs)^{-1}\) locally along the axis. There are linear isometric
equivalences \(U_t:V\to W\) for all real \(t\), with
\[
 U_t=r(it)^{-1}J_t,\qquad U_t^{-1}=s(it)^{-1}J'_t
 \quad(t\in D).
\]
For each fixed vector the forward and inverse columns are real analytic
on the entire axis, including points where the original formulas may
have poles. No completeness or operator norm analyticity is required.
