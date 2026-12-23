# Finite-place approximation preserving conjugate tensors

The two copies in Arthur, *A stable trace formula III*, §6, p. 74 of
the retained PDF, call for tests $f\otimes\overline g$. To preserve this
form in the passage from Hecke tests to Schwartz tests we refine the
fixed-level approximation of `Ordinary.Nonarchimedean`, based on the
seminorms of Waldspurger, *La formule de Plancherel pour les groupes
p-adiques*, III.6, p. 271.

Let $\sigma$ be the height pulled back from the quotient. Suppose a
function $\tau\leq\sigma$ is bi-invariant under a compact open subgroup
and the truncations $u_n=1_{\tau\leq n}f$ are tests in the same Schwartz
model as $f$. The difference vanishes on $\{\sigma\leq n\}$. Elsewhere
its absolute value is at most $|f|$. Thus `nu_error_le` and the ordinary
height tail estimate give

$$
 \nu_r(u_n-f)\leq \nu_r(f-1_{\sigma\leq n}f)
 \leq (1+n)^{-1}\nu_{r+1}(f).
$$

The intersection of a level of $f$ with a level of $\tau$ works for
every $u_n$. The estimate gives convergence in the seminorm topology
at that level. The continuous inclusions of the level into the central
Schwartz space and then the finite-place test model yield
`tendsto_finiteTruncation_of_le`.

`finiteCutoff` takes $\tau=\sigma$. Compact sublevels modulo the center,
the open level of $\sigma$ and central invariance imply Hecke membership.
For a tensor take
$\tau(x,y)=\max(\sigma_1(x),\sigma_2(y))$.
The product of the two levels works for $\tau$, and nonnegativity gives
$\tau\leq\sigma_1+\sigma_2$. This cutoff is exactly the tensor of the
individual cutoffs, with the second one conjugated.

`RationalTest.cutoffFinite` uses the same integer $n$ on every rational
component. The component and pair homeomorphisms reduce convergence to
the individual cases. In particular `tendsto_heckeFiniteTensorConj`
gives convergence through Hecke tensors in the full product Schwartz
topology. Two continuous distributions agreeing on all those Hecke
tensors agree on every Schwartz conjugate tensor, since their equalizer
is closed.
