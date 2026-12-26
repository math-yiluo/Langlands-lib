# Convergence of the terms of the local trace formula for SL₂

The reference is James Arthur, *A local trace formula*, Publ. Math. IHÉS 73 (1991)
(`arthur-1991-local-trace-formula`, SHA-256
`5e00ef6f25bc851238023223a2025e3e81aea6d37aa2e3faa058032ea36eca97`). The relevant passages include the truncated kernel (3.3) on p. 21, the proof of Lemma 4.3
on pp. 31–32, Proposition 6.1 on
p. 46, and the convergence of (12.9) at the start of the proof of Theorem 12.2
on p. 91.

## Statement

`SLTwoConvergenceStatement` concerns absolute convergence on the geometric
side for $G=SL_2$. Its hypotheses are those of `SLTwoVolumeExpansionStatement`
without $\delta$. Let $F$ be a nonarchimedean local field of characteristic
zero and $dg$ a Haar measure on $SL_2(F)$. Normalize Haar measure $dt$ on
the diagonal torus $M_0(F)$ so that the kernel of $H_0$ has volume $1$.
Take a measure $dq$ on $SL_2(F)/M_0(F)$ satisfying the Weil formula
`IsWeilQuotient F dg dt dq` and $\ell>0$ with `lattice F` $=\ell\mathbb Z$.
Let $\zeta$ be a character of the finite centre $Z=\{\pm1\}$ with values
in the unit circle and $f_1,f_2$ locally constant, compactly supported functions
with $f_i(zx)=\zeta(z)^{-1}f_i(x)$ for $z\in Z$. Let $\nu$ be the image of $dg$
on $SL_2(F)/Z$ and $\mu_a=\ell^{-1}\lambda$ on $\mathfrak a_{M_0}=\mathbb R$.
The conclusion includes σ-finiteness of $dq$ and the following integrability results.

1. For every $T\in\mathbb R$, the function $x\mapsto K(x,x)\,u(x,T)$ on
   $SL_2(F)/Z$ (evaluated at the chosen representatives) is $\nu$-integrable,
   where $K$ is `kernel ν f₁ f₂` and $u(\cdot,T)$ is the truncation function
   of `truncationData F`. This is the absolute convergence of the truncated
   kernel $K^T(f)$ of (3.3) (`truncatedKernel`). Here $A_G(F)Z(F)=Z$.
2. For every $\gamma\in M_0(F)$ with $D(\gamma)\ne0$, the three functions
   $$
   (q_1,q_2)\mapsto f_1(y_1\gamma y_1^{-1})\,\overline{f_2(y_2\gamma
   y_2^{-1})}\,w(y_1^{-1},y_2^{-1}),\qquad y_i \text{ the representative of }
   q_i,
   $$
   for the weights $w=1$, $w=\tilde v_{M_0}$ (`constantWeight`) and
   $w=v_{M_0}$ (`volumeWeight F μa`), are integrable on
   $(SL_2(F)/M_0(F))^2$ for $dq\times dq$. These are the integrands of
   `orbitalProduct`, `weightedOrbital` and `volumeOrbital`.
3. The functions `orbitalProduct F dq f₁ f₂`, `weightedOrbital F dq f₁ f₂`
   and `volumeOrbital F μa dq f₁ f₂` of $\gamma\in M_0(F)$ are integrable for
   $dt$.
4. For every regular elliptic $x$, the function $y\mapsto\overline{f_2(y^{-1}xy)}$
   is integrable on $SL_2(F)$. The function
   $x\mapsto f_1(x)\int_{SL_2(F)}\overline{f_2(y^{-1}xy)}\,dy$
   is integrable on the regular elliptic set `ellipticSet F` for $dg$.
   This gives the outer integrand of the term $M=G$ (`ellipticTerm`).

The terms are defined in `SLTwoGeometric` and `SLTwoVolumeWeight`, the kernel
and the truncation in `Kernel`, and the data of $SL_2(F)$ in
`SLTwoTruncation`.

## Relation to the sources

The truncated kernel (3.3) converges for each $T$ because $u(\cdot,T)$ is the
characteristic function of a set that is compact modulo $A_G(F)$, and Arthur
notes in the proof of Theorem 12.2 that the integrand of (12.9) is a locally
integrable function of compact support (cf. Lemma 4.3). Item 3 for `weightedOrbital` is the
corresponding fact for the expansion of Proposition 6.1, and item 2 is the
convergence of the weighted orbital integrals at $G$-regular points. The
product measure formulation of item 2 permits Fubini's theorem for the
iterated integrals in the definitions. The kernel integral defining $K(x,y)$
itself is covered separately by `SLTwoLocalTruncationStatement` part 1.
This file states the convergence assertion and does not prove it.

## Mathematical reasons

- The σ-finiteness conclusion follows from the Weil formula. Cover $G(F)$ by
  countably many translates of the compact open subgroup $K$. For each
  translate $gK$, integrate its indicator first over the torus fibres.
  The result is the indicator of the image of $gK$ in the quotient, since
  $K\cap M_0(F)$ has volume one. Its integral is the positive finite volume
  of $gK$, so these measurable images give a countable cover of finite measure.
- In item 1, $u(\cdot,T)$ is the characteristic function of
  $K\{m\in M_0(F):|H_0(m)|\le|T|\}K$, a compact set, and $K(x,x)$ is bounded
  and invariant under $Z$. By the $\zeta^{-1}$-equivariance the integrand
  does not depend on the representatives.
- For item 2, when $\gamma$ is regular in the split torus, $x\mapsto x^{-1}\gamma x$
  is a proper map $M_0(F)\backslash G(F)\to G(F)$, so the integrands are
  compactly supported, and the weights are locally bounded and invariant
  under $M_0(F)\times M_0(F)$.
- For item 3, $|D(\gamma)|^{1/2}$ times an orbital integral is bounded and
  compactly supported on $M_0(F)$, and $v_{M_0}(x_1,x_2)$ is
  $\ell^{-1}$ times the sum of the nonnegative functions
  $H_{\bar B}(x_i)-H_B(x_i)$ (`volumeWeight_smul_volume`), so the weighted
  terms grow at most like $\log|D(\gamma)|$ near the singular set, which is
  integrable.
- In item 4 the closed regular elliptic orbit and compact centralizer give
  a proper orbit map from $G(F)$, so the inner integrand has compact support.
  For the outer integral apply Weyl integration to the absolute-value tests.
  The factor $|D|$ cancels the two orbital integral bounds of order
  $|D|^{-1/2}$, leaving a bounded integrand on each compact elliptic torus.
