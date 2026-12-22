# Decay of a difference of parabolic kernels: proof

The module `Langlands.TraceFormula.GeometricKernel.RadicalDecayProof` proves
`Adelic.radicalDecay : Adelic.RadicalDecayStatement`. Its auxiliary lemmas live in the
namespace `Adelic.RadicalDecayProof`. The proof writes both kernels as radical averages of
one function, telescopes over the omitted simple roots one at a time, and bounds each step
with the decay estimate for unipotent constant terms.

## Constants

Apply `SiegelSupportStatement` to the compact closed support of $f$ and to $r$. This gives
$c_0>0$. Apply `KernelGrowthStatement` to $f$. This gives an open subgroup $L$ of the finite
adelic points and an exponent $e$. It also gives the regularity of the restricted sums
$\Phi_s(x)$ and, for every word $w$ of directions, a constant $B_w$ with
$\|D^w\Phi_s(x)(y)\|\le B_wH_\rho(x)^e$ for all $s,x,y$.

The proof takes $c=c_0+1$, because the support statement needs the strict inequality
$c_0<\alpha(H_0(x))$, and the exponent $e$. For a decay order $m$ it sets
$n=m\,[F:\mathbb Q]$ and
$$
B_m=|\Delta_0|\cdot C_{\mathrm{tot}}\cdot C_{\mathrm{word}}.
$$
Here $\Delta_0$ is the finite set of simple relative roots. $C_{\mathrm{tot}}$ is the sum
of the step constants of `step_decay` over all pairs $\alpha\in S'\subseteq\Delta_0$, for
the decay order $n$. $C_{\mathrm{word}}$ is the sum of the constants $B_w$ over the words
of length $n$ in the vectors of a fixed basis of the model space. None of these depends
on $R$, $S$, $\chi$, $s$, $x$ or $t$.

## The kernels as radical averages

Write $x=p\,a\,k$ with $p$ in the compact prefix, $a$ in the positive real torus and $k$ in
the compact subgroup (`mem_siegelSet_iff`). Then $H_0(x)=H_0(a)$ by
`height_siegel_product`, and $\alpha(H_0(x))$ is the logarithm of the norm character of
$\alpha$ at $a$ by `eval_height_positiveTorusMap`.

Let $s'=s\cap P_R(F)$, let $f_1$ be the central average of $f$, and let
$\varphi(z)=\sum_{\delta\in G(F)\cap s'}f_1(x^{-1}\delta\,\theta(z))$. This is the sum
$\Phi_{s'}(x)$ of `KernelGrowthStatement`.

* `kernel_eq_mul_average`: if the integrand of the kernel of $J$ at $(x,x)$ equals
  $\chi(x)\varphi(ux)$ at every adelic point $u$ of the radical $N_J$, then the kernel is
  $\chi(x)$ times the average of $\varphi$ along $N_J$ at $x$.
* `rationalSum_eq_mul`: a sum over $P$ whose nonzero terms all lie in a subgroup
  $Q\le P$ equals the character factor times the sum over any $\Gamma\ge Q$ restricted to
  $s\cap Q$.
* For $J=R$, take $Q=P=P_R(F)$ and $\Gamma=G(F)$.
* For $J=S$, a nonzero term at $\delta\in P_S(F)\cap s$ gives a central translate of
  $x^{-1}\delta\,\theta(ux)$ in the closed support of $f$
  (`exists_mem_tsupport_of_average_ne_zero`). For $\alpha\in S\setminus R$ we have
  $\alpha(H_0(x))\ge t\ge c_0+1>c_0$. The support statement therefore puts $\delta$ in
  $P_R(F)$. Since $P_R(F)\le P_S(F)$ (`parabolic_le_parabolic`), the same rewriting
  applies.

Hence $K_{S,s}(x,x)-K_{R,s}(x,x)=\chi(x)\bigl(A_S\varphi(x)-A_R\varphi(x)\bigr)$, where
$A_J$ is the normalized average along the rational quotient of $N_J$ and $|\chi(x)|=1$.

`isRationalInvariant_rationalSum` shows that $\varphi$ is invariant under left translation
by $N_R(F)$. The based action carries the standard parabolic of $R$ to itself
(`image_roots`, `adelicPointsIso_mem_parabolic`), and
$d\,\theta(u)\in s\iff d\in s$ for $d\in P_R(F)$ and $u\in N_R(F)$. So the substitution
$\delta\mapsto\delta\,\theta(c)$, for $c\in N_R(F)$, permutes the summation set.

## Telescope

`norm_sub_le_card_mul`: let $R_F\subseteq S_F$ be finite sets and $\Phi$ a function on
finite sets. If $\|\Phi(S')-\Phi(S'\setminus\{\alpha\})\|\le M$ whenever
$R_F\subseteq S'\subseteq S_F$ and $\alpha\in S'\setminus R_F$, then
$\|\Phi(S_F)-\Phi(R_F)\|\le|S_F\setminus R_F|\,M$. The proof applies this to
$\Phi(S')=A_{S'}\varphi(x)$, and $|S\setminus R|\le|\Delta_0|$.

For a step $(S',\alpha)$, the inclusion $R\subseteq S'\setminus\{\alpha\}$ gives
$N_{S'\setminus\{\alpha\}}\le N_R$ (`radical_le_radical`). So $\varphi$ is invariant under
$N_{S'\setminus\{\alpha\}}(F)$. The derivatives of order $n$ of $\varphi$ along basis
words are bounded by $M=C_{\mathrm{word}}H_\rho(x)^e$ at every point. Every
$\beta\in S'\subseteq S$ satisfies $\beta(H_0(a))\ge -r$. `step_decay` then bounds the
step by $C(S',\alpha)\,\delta_\alpha(a)^n M$. By `relativeCharacterDecay_pow_log`,
$$
\delta_\alpha(a)^n=\exp\Bigl(-\tfrac{n}{[F:\mathbb Q]}\,\alpha(H_0(a))\Bigr)
=\exp(-m\,\alpha(H_0(x)))\le\exp(-mt).
$$

## One step: `step_decay`

Fix $\alpha\in S\subseteq\Delta_0$ and a function $g$ with these properties: it is
continuous, smooth in the archimedean variable and right invariant under $L$; it is
invariant under $N_{S\setminus\{\alpha\}}(F)$; all its iterated directional derivatives are
bounded; and its derivatives of order $n$ along basis words are bounded by $M$. Let
$h=A_Sg-A_{S\setminus\{\alpha\}}g$. In the Lean statement the two averages are the
subgroup constant terms along the two radicals.

* `adelicConstantTermDirectionalGrowth`, with growth exponent zero, gives both constant
  terms continuous, smooth and right $L$-invariant. It also shows that directional
  derivatives commute with them.
* $h$ is left invariant under $N_S(\mathbb A)$ (`average_subgroup_mul`).
* $h$ is invariant under $N_{\Delta_0\setminus\{\alpha\}}(F)$. This uses
  `average_rational_mul` for $A_S$, since $N_{\Delta_0\setminus\{\alpha\}}$ normalizes
  $N_S$ (`radical_isNormalizedBy`). For $A_{S\setminus\{\alpha\}}$ it uses full adelic
  invariance, since $N_{\Delta_0\setminus\{\alpha\}}\le N_{S\setminus\{\alpha\}}$.
* The average of $h$ along $N_{\Delta_0\setminus\{\alpha\}}$ vanishes
  (`average_average_sub_eq_zero`). Every adelic point of $N_{S\setminus\{\alpha\}}$ is a
  product of points of $N_{\Delta_0\setminus\{\alpha\}}$ and $N_S$
  (`exists_mul_of_mem_radical_inter`, from `standardUnipotent_inter_subset_mul`).
  Composed averages are then computed with `integral_integral_out_eq`.
* The derivatives of order $n$ of $h$ along basis words are bounded by $2M$, since each
  average is taken against a probability measure (`norm_average_le`).

`exists_standardLeviContractionModulo` gives the contraction of the radical of
$\Delta_0\setminus\{\alpha\}$ by the positive torus. It applies on the weak chamber
$\{\beta(H_0(a))\ge -B,\ \beta\in S\}$, modulo the compact prefix $\Omega$, which lies in
the minimal standard parabolic (`compactPrefix_subset_parabolic`). The rate is
$\delta_\alpha(a)$, which is bounded on that chamber by $\exp(B/[F:\mathbb Q])$.
`adelicUnipotentDecayModulo` then gives
$\|h(p\,a\,k)\|\le C_1\,\delta_\alpha(a)^n\cdot 2M$ for $p\in\Omega$, $a$ in the chamber
and $k$ in a compact set. The step constant is $2C_1$.

## Origin

Labesse–Waldspurger, *La formule des traces tordue*,
`labesse-waldspurger-2012-friday-morning-seminar`, file `1204.2888.tex`. The support and
alternating sum of Proposition 9.1.1 are at lines 9592–9639, cancellation and decay at
lines 9764–9802 and 9833–9862, and the erratum on the radical of $P$ at lines
17375–17376. The page `RadicalDecay.md` records the same source with hashes. The bound
itself is the intermediate estimate stated in `RadicalDecay.lean`. The proof above derives
it from the Library's support, kernel growth, contraction and unipotent decay results. It
does not transcribe an argument of the source line by line.
