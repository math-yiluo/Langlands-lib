# Regrouping the geometric diagonal by the ordinary lower parabolic: the proof

`Langlands.TraceFormula.GeometricKernel.Adelic.expansion` proves
[`Adelic.ExpansionStatement`](Expansion.md). The statement formulates the
relative partition step in Labesse–Waldspurger, *La formule des traces
tordue*, `labesse-waldspurger-2012-friday-morning-seminar`, folder SHA-256
`5ec894a8148b92d96ef54d26f3245627224c138065bd401f535c05ec7a13cd71`, file
`1204.2888.tex`, SHA-256
`05ed4ee94565290cfd17270875e0febc0ab9683afa14101cca9873cea70611ae`, lines
9885–9908, in the proof of Theorem 9.1.2. The proof follows the relative
partition argument of `Global.ArthurTruncation.truncation_eq_relativePartitionSum`
in `Global.ArthurTruncationExpansion`, with the ordinary truncation term
replaced by one twisted parabolic term of the geometric diagonal.

Notation: $\Delta$ is `simpleFinset ν hG hi`, the simple relative roots as a
finite set, $H$ is the minimal height `ArthurTruncation.height hi hK hρ`, and
for a twisted index $I$ (a set of $\sigma$-orbits, $\sigma=$ `b.perm`) the
ordinary Levi roots are $J_I=$ `roots b.perm I`. The twisted cutoff is
$\hat\tau_I(H(y)-p)$ (`TwistedParabolic.tauHat`), $K_I$ is the parabolic kernel
`kernel i ν hG J_I θ ω f s`, $F^Q(y,p)$ is `siegelIndicator … Q T₁ p y` and
$\tau_Q^S$ is `ArthurRelative.tau hG hi ν D Q S`. The coefficient
`relativePartitionCoefficient … p Q S y` is $F^Q(y,p)\,\tau_Q^S(H(y)-p)$.

The helper lemmas are in the namespace `Adelic.ExpansionProof`.

## Helper lemmas

- `mem_parabolic_iff`: the subgroup `Adelic.parabolic i ν J` of rational points
  of the standard parabolic is the subgroup `parabolicRationalImage` of Arthur's
  truncation, by `mem_parabolicRationalImage_iff` and `rationalImage_eq_map`.
- `parabolic_mono`: for $J_1\subseteq J_2\subseteq\Delta$,
  $P_{J_1}(F)\subseteq P_{J_2}(F)$, from `parabolicRationalImage_mono`.
- `twistedTauHat_mul_left`: for $t\in P_{J_I}(F)$,
  $\hat\tau_I(H(ty)-p)=\hat\tau_I(H(y)-p)$. The difference $H(ty)-H(y)$ lies in
  the real span of the coroots of $J_I$ (`Idempotence.height_sub_mem_span`),
  and `TwistedParabolic.project_eq_zero_of_mem_corootSpan` shows that the
  orbit projection `project` of $I$ kills that span. Since `tauHat` depends
  only on this projection, the two values agree.
- `cast_tsum_int_of_finite_support`: the complex sum of a finitely supported
  integer family is the cast of its integer sum.

## One parabolic term

`parabolicDiagonal_eq_relativeSum` treats one term
$\sum_{\gamma\in P(F)\backslash G(F)}\mathrm{cut}(\gamma x)K(\gamma x,\gamma x)$
(`GeometricKernel.parabolicDiagonal`), for a finite set $S\subseteq\Delta$ with
$S=J$ as sets. Its hypotheses are: the cutoff and the diagonal of $K$ are left
$P(F)$-invariant; $\gamma\mapsto\mathrm{cut}(\gamma x)$ has finite support on
$P(F)\backslash G(F)$; and the relative Siegel partition holds on
$Q(F)\backslash S'(F)$ for every $S'\subseteq\Delta$ and every point. With
$g_R(y)=F^R(y,p)\tau_R^S(H(y)-p)\,\mathrm{cut}(y)K(y,y)$ it proves, for each
$R\subseteq S$, that $\delta\mapsto g_R(\delta x)$ has finite support on
$R(F)\backslash G(F)$, and

$$
\sum_{\gamma\in P(F)\backslash G(F)}\mathrm{cut}(\gamma x)K(\gamma x,\gamma x)
=\sum_{R\subseteq S}\ \sum_{\delta\in R(F)\backslash G(F)} g_R(\delta x).
$$

The proof applies `Global.ArthurTruncation.rightCosetPartitionRegrouping` on
$\Gamma=G(F)$ to the ordinary family indexed by $\Delta$'s subsets, with
subgroups $P_{S'}(F)$ (`parabolicRationalSubgroup`), the upper coefficient
$a_{S'}(\gamma)=\mathrm{cut}(\gamma x)K(\gamma x,\gamma x)$ for $S'=S$ and
$a_{S'}=0$ otherwise, and the lower coefficient
$b_{R,S'}(\gamma)=F^R(\gamma x,p)\tau_R^{S'}(H(\gamma x)-p)$. Its hypotheses
are checked as follows.

- Monotonicity of the subgroups is `parabolicRationalImage_mono`.
- Invariance of $a_S$ is the invariance of the cutoff and of the kernel
  diagonal; $a_{S'}=0$ is invariant trivially.
- Invariance of $b_{R,S'}$ under $R(F)$ is `siegelIndicator_mul_left` for
  $F^R$ and `tau_height_mul_left` for $\tau_R^{S'}(H(\cdot)-p)$.
- Finite support of $a_{S'}$ on $S'(F)\backslash G(F)$ is the assumed finite
  support of the cutoff for $S'=S$, and trivial otherwise.
- The partition hypothesis at the representative $\gamma$ of a coset of
  $S'(F)\backslash G(F)$ is the relative Siegel partition at the point
  $\gamma x$; the integer identity $\sum=1$ is cast to $\mathbb C$ with
  `cast_tsum_int_of_finite_support`, using the finite support it provides.

The regrouping gives finite support of $\delta\mapsto a_S(\delta)b_{R,S}(\delta)$
on $R(F)\backslash G(F)$, which is the finite support claim, and the identity

$$
\sum_{S'\subseteq\Delta}\sum_{S'(F)\backslash G(F)} a_{S'}
=\sum_{R\subseteq\Delta}\ \sum_{S'\supseteq R}\ \sum_{R(F)\backslash G(F)}
a_{S'}\,b_{R,S'}.
$$

On the left only $S'=S$ contributes (`Finset.sum_eq_single_of_mem`), which is
the parabolic term. On the right only $S'=S$ contributes in the inner sum, so
the term of $R$ is $\sum_\delta a_S b_{R,S}$ when $R\subseteq S$ and $0$
otherwise; filtering the subsets of $\Delta$ by $R\subseteq S$ leaves the
subsets of $S$. Finally $a_S b_{R,S}=g_R$ pointwise.

## The main theorem

`expansion` takes the threshold $c=c_0+1$, where $c_0$ is the strict threshold
of `IsRelativeSiegelPartition` for the given compact factors and $T_1$. If every
simple root value of $p$ is at least $c$, it exceeds $c_0$, so the relative
partition holds at $p$ for every $S'\subseteq\Delta$ and every point.

For each twisted index $I$ let $S_I$ be the filter of $\Delta$ by membership in
$J_I$; then $S_I=J_I$ as sets because $J_I\subseteq\Delta$ (`roots_subset`).
Put $g_{I,Q}(y)=F^Q(y,p)\tau_Q^{S_I}(H(y)-p)\,\hat\tau_I(H(y)-p)K_I(y,y)$.

- **Finite support of the twisted cutoff.** The compactness part of
  `CutoffBoundsStatement`, applied to the singleton $\{x\}$, says that only
  finitely many cosets of $P_{J_I}(F)\backslash G(F)$ give a nonzero
  $\hat\tau_I(H(\gamma x)-p)$.
- **One term per index.** `parabolicDiagonal_eq_relativeSum` applies to the
  term of $I$ with $S=S_I$: the cutoff is invariant by
  `twistedTauHat_mul_left`, the kernel diagonal by the hypothesis of the
  statement, and the finite support is the previous point.
- **The relative summand.** Unfolding `relativeKernel` and
  `relativeCoefficient`, for every $Q$ and $y$
  $$W_Q(y)=\sum_I [Q\subseteq S_I]\,(-1)^{e_I}\,g_{I,Q}(y),$$
  where $e_I$ is `exponent b.perm I`. Here $Q\subseteq J_I$ as sets is
  $Q\subseteq S_I$ as finite sets, and $\tau_Q^{J_I}=\tau_Q^{S_I}$ since
  $S_I=J_I$; the casts of the integer products are expanded with `push_cast`.
- **Invariance.** For $Q\subseteq S_I$ and $t\in Q(F)$ each $g_{I,Q}$ is left
  $t$-invariant: $F^Q$ by `siegelIndicator_mul_left`, $\tau_Q^{S_I}$ by
  `tau_height_mul_left`, and, since $t\in P_{J_I}(F)$ by `parabolic_mono`, the
  cutoff by `twistedTauHat_mul_left` and the kernel diagonal by hypothesis.
  The displayed formula for $W_Q$ then gives $W_Q(ty)=W_Q(y)$.
- **Finite support.** By the displayed formula, the support of
  $\delta\mapsto W_Q(\delta x)$ on $Q(F)\backslash G(F)$ lies in the finite
  union over $I$ of the supports of
  $\delta\mapsto[Q\subseteq S_I](-1)^{e_I}g_{I,Q}(\delta x)$
  (`Finset.support_sum`). Each is empty if $Q\not\subseteq S_I$ and otherwise
  contained in the finite support given by `parabolicDiagonal_eq_relativeSum`.

The identity is a chain of four exchanges.

1. `diagonal` unfolds by definition to
   $\sum_I(-1)^{e_I}\sum_{P_{J_I}(F)\backslash G(F)}\hat\tau_I K_I$.
2. Each parabolic term is replaced by
   $\sum_{Q\subseteq S_I}\sum_{Q(F)\backslash G(F)}g_{I,Q}(\delta x)$; the
   sign is distributed over this finite sum, and the sum over the subsets of
   $S_I$ is written as the sum over all $Q\subseteq\Delta$ of the term times
   $[Q\subseteq S_I]$ (`Finset.sum_subset`).
3. The two finite sums over $I$ and $Q$ are exchanged (`Finset.sum_comm`).
4. For fixed $Q$, the finite sum over $I$ and the sum over
   $Q(F)\backslash G(F)$ are exchanged by `Summable.tsum_finsetSum`. Each
   summand $\delta\mapsto[Q\subseteq S_I](-1)^{e_I}g_{I,Q}(\delta x)$ is
   summable because it has finite support (previous point), and the constant
   $(-1)^{e_I}$ comes out of the sum by `tsum_mul_left`. By the displayed
   formula the resulting inner sum is $W_Q(\delta x)$, the summand $R\,Q\,\delta$
   of the statement.

This gives $k_s^p(x)=\sum_{Q\subseteq\Delta}\sum_{\delta}W_Q(\delta x)$.
