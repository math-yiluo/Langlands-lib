# Subtracting proper Levi terms

James Arthur, *A stable trace formula I. General expansions*
(`arthur-stable-trace-formula-I`, SHA-256
`16d531cfb5fec53364b51b35fa2fa63b333d768f393af9b486393261179b17cb`),
§1 p. 12, §2 p. 26 (2.2)–(2.3), §3 pp. 36–39 (3.1)–(3.4) and the
local recursion on p. 39, uses two subtractions over proper Levi subgroups.
`Langlands.TraceFormula.Ordinary.LeviSystem.subtractProper` is their common
recursion with the tests and coefficients as parameters.

## Indices and weights

Fix a connected reductive group scheme over a field and a maximal split torus
$T$ with inclusion $i$. A `LeviSystem` consists of these data. They can be
taken directly from an ordinary group or, via `ofComponent`, from any
`Stabilization.Geometric.Component` with such a torus. In particular this
applies to `K.component j` for `K : Stabilization.Geometric.KFamily F`, with
rational points definitionally `Component.points (K.component j)`. All
constructions here are for one component.

`Levi` uses `SemistandardSpectralLevi i`. Its elements are distinct Levi
subgroup functors containing $T$, compared on all test schemes. A parabolic
witness is required only to exist. The finite type is obtained by the
surjective projection from `semistandardSpectralFiniteness`. The zero
cocharacter gives `ambient`, the full group. `minimal_le` uses the
fixed-torus cocharacter description to show that every Levi contains
$Z_G(T)$, the minimal Levi in these conventions.

`weylOrder M` counts the image of $N_G(T)(F)\cap M(F)$ in
$N_G(T)(F)/Z_G(T)(F)$. This is positive by finiteness of the relative Weyl
group. For the ambient Levi surjectivity of the quotient map identifies the
image with the entire group. `weight L M` is the complex ratio
$w(L,M)=|W_0^M|/|W_0^L|$. `weight_self` and `weight_mul` follow by cancellation
of the nonzero order. The formula for the ratio is defined for all pairs,
with the application to $M\subseteq L$.

## Recursion and comparison

For a type $H_L$ of tests at each Levi, a map $\phi^L_M:H_L\to H_M$ for each
$M\subsetneq L$, functions $J_L:H_L\to\mathbb C$ and scalars $c(L,M)$,
`subtractProper_eq` unfolds well-founded recursion on the finite order to give
\[
 B_L(f)=J_L(f)-\sum_{M\subsetneq L} c(L,M) B_M(\phi^L_M f).
\]
The global specialization takes $c=w$. For the local recursion one uses
$c=1$ and terms supported on overgroups of the inducing Levi. In either case
$\phi$ here takes values in tests, so the intended input is a lift of the
weighted character image in (2.3).

* `subtractProper_lift` compares two such lifts with equal images under maps
  $q_M:H_M\to Q_M$, assuming $B_M$ for the first lift is constant on the
  fibres of $q_M$ for each proper $M$. Replace the first lift inside $B_M$
  by the second and apply induction to $B_M$ itself. This only needs
  factorization of the subtracted functions on smaller groups.
* `subtractProper_compare` works with relations between two families of
  tests. Equality of the original values on related tests and preservation
  of the relations under the two lifts imply equality of the subtracted
  values by induction, one summand at a time.
* `hasSum_subtractProper` assumes unconditional summation of the original
  values on every test to $J_L(f)$. Inductively the smaller terms have the
  same property. Multiply their sums by $c(L,M)$, sum over the finite Levi
  index, and subtract from the sum at $L$. This gives unconditional
  summation in $\mathbb C$, hence absolute convergence, including when the
  summation index is the set of radii in (3.4).

These results give the induction step. They do not construct the test
spaces, the global noninvariant distributions, their initial summability,
the maps (2.3), or the invariant factorization and multiplier estimates.
