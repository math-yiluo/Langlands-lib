# Analytic continuation of the outside coefficients on the unitary axis

J. Arthur, *A stable trace formula I. General expansions*
(`arthur-stable-trace-formula-I`, SHA-256
`16d531cfb5fec53364b51b35fa2fa63b333d768f393af9b486393261179b17cb`),
§3, Lemma 3.2, pp. 42–45, deduces (3.9) by induction from the
splitting of (3.10). `estimate_continuation` formalizes that deduction
with a separate domain for the comparison of the normalizing factors.

## Regular parameters

Write $a=\mathfrak a_M$ and use $L$ also for the subspace
$\mathfrak a_L$. Each entry of `Coefficients a` is a function on
$V_L=a\cap L^\perp$. `values` evaluates it by orthogonal projection.
For each root $\alpha$, fix a dense open subset $D_\alpha$ of the
real line. The set `regularSet` in $V_L$ requires
$\langle v_\alpha,x\rangle\in D_\alpha$ whenever the projection
$v_\alpha$ of $\alpha$ to $a$ is nonzero and lies in $V_L$.

Each active coordinate is a surjective continuous linear functional,
hence open. Its inverse image of $D_\alpha$ is dense open. A finite
intersection gives `dense_regularSet`. If $L\subseteq U$ as subspaces,
projection from $V_L$ to $V_U$ preserves regularity because every
coordinate needed in $V_U$ belongs to that smaller space.

## Hypotheses and conclusion

Use $p,q,g$ for the outside, local and fixed-parabolic global
coefficients. Assume `AnalyticEstimate` for $q$ and $g$ at every
Levi. For each ambient Levi, use the subsystem $S$ of roots vanishing
at a regular point of its split space. `HasComparison` at a regular
parameter asks for the following data.

* The outside and local families have the prescribed face limits
  $p$ and $q$ at the projected parameters, with $q_M^M=1$.
* Their chamber product agrees as a germ with the reciprocal
  rank-one half-shift product of `OutsideCorrection`. Its one-variable
  factors are differentiable and normalized to one at shift zero.
* The fixed-parabolic family has Levi-dependent limits. The ambient
  limit is the specified value of $g$.

Define `continuation` at $x$ as the limit of $p_L$ through regular
parameters tending to $x$. The theorem proves that this function
agrees with $p_L$ on the regular set and is real analytic on $V_L$,
with

$$\int_{V_L} |\operatorname{continuation}_L(x)|\,
   (1+\|x\|)^{-N}\,dx < \infty$$

for some nonnegative integer $N$ for each $L$. The estimates for
$q,g$ and the comparison for the automorphic factors are separate
inputs to this result.

## Induction

Use strong induction on $\dim a-\dim L$. For each Levi space $L$,
choose a regular point in it. The associated subsystem $S$ has
centre $L$. A Levi space of $S$ inside $a$ is also a Levi space
of the original root system, as `levi_of_subset` shows by taking a
regular point for the larger system. Each outside index $U$ in
`lower` strictly contains $L$ as a subspace, so the induction
hypothesis applies.

Subtract `lower` formed with the continued coefficients from $g_L$.
`estimate_lower` uses the product estimate for complementary spaces
and finite summation. This gives an analytic function with the
required weighted integral. On the regular set the continued entries
agree with the original ones at every projected parameter. The
subtraction formula `recursion_of_halfShift` therefore identifies
this function with $p_L$ there. Its continuity and density of the
regular set identify it everywhere with `continuation`. This also
covers relative dimension zero, when the lower sum is empty.
