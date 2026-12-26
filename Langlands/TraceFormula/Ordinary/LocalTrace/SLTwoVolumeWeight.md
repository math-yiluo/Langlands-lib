# The local trace formula for SL₂ with the volume weight

Sources: James Arthur, *A local trace formula*, Publ. Math. IHÉS 73 (1991)
(`arthur-1991-local-trace-formula`, SHA-256
`5e00ef6f25bc851238023223a2025e3e81aea6d37aa2e3faa058032ea36eca97`), printed
pages: the measures on $\mathfrak a_M$ on p. 11, (12.1), (12.2) on p. 88,
Theorem 12.2 with (12.9) on p. 91, (12.12), (12.13) on p. 92; James Arthur,
*On elliptic tempered characters*, Acta Math. 171 (1993)
(`arthur-1993-elliptic-tempered-characters`, SHA-256
`252586bd9b5a50d81757ffb361c0d1836dabf3a421273066818dd56dab9be2c9`), §4,
(4.1) on pp. 98–99 and Proposition 4.1 on p. 100; James Arthur, *A stable
trace formula III* (2003) (`arthur-stable-trace-formula-III`, SHA-256
`47e66b17ffa93aa45ef0be2ccedabfb250685e04521dadcef6874c8dff8e63db`), §6,
(6.3) on p. 76.

The module `SLTwoGeometric` defines the terms of Arthur's Proposition 6.1 for
$G=SL_2$: the expansion of the constant term $\tilde J(f)$ of the truncated
kernel, with the weight $\tilde v_{M_0}(x_1,x_2)$, a constant term of a count
of lattice points. The final local trace formula (Theorem 12.2), the formula
(4.1) of *On elliptic tempered characters* and the expansion (6.3) of *A
stable trace formula III* use instead the weight $v_M(x_1,x_2)$ of (12.1), a
volume:
$$
J(f)=\sum_{M\in\mathcal L}|W_0^M|\,|W_0^G|^{-1}(-1)^{\dim(A_M/A_G)}
\int_{\Gamma_{\mathrm{ell}}(M(F))}J_M(\gamma,f)\,d\gamma .
$$
This file defines the terms of this expansion for $G=SL_2$ (Mathlib's
`SpecialLinearGroup (Fin 2) F`) over a field $F$ with an ultrametric absolute
value, for the test $f_1\times\bar f_2$ of the central-data setting, and a
distribution $J$ built from $\tilde J$. It uses $H_B$ (`heightUpper`), $H_{\bar
B}$ (`heightLower`), the discriminant, the normalized absolute value, the
term $M=G$ (`ellipticTerm`) and the conventions for the integrals over
$M_0(F)\backslash G(F)$ of `SLTwoGeometric`, and the truncated distribution
`localDistribution` of the module `Kernel` with the data `truncationData F`,
`lattice F` and `root` of `SLTwoTruncation`.

## The weight $v_{M_0}$

For $x=(x_1,x_2)$ in $G(F)\times G(F)$, Arthur's (12.1) is the $(G,M)$-family
$v_P(\Lambda,x)=e^{-\Lambda(H_P(x_2)-H_{\bar P}(x_1))}$, $P\in\mathcal P(M)$,
with $\bar P$ the parabolic subgroup opposite to $P$, and $v_M(x)$ is the
volume in $\mathfrak a_M/\mathfrak a_G$ of the convex hull of the points
$-H_P(x_2)+H_{\bar P}(x_1)$, $P\in\mathcal P(M)$. For $SL_2$ and $M=M_0$ the
groups $P$ are $B$ and $\bar B$, $\mathfrak a_G=0$, and $\mathfrak a_{M_0}$ is
$\mathbb R$ with the coordinate $H_0(\mathrm{diag}(a,a^{-1}))=\log\|a\|$; the
two points are $H_{\bar B}(x_1)-H_B(x_2)$ and $H_B(x_1)-H_{\bar B}(x_2)$, and
the convex hull is the closed segment between them.

- `volumeWeight F μa x₁ x₂` is $v_{M_0}(x_1,x_2)$: the measure, for a measure
  `μa` on $\mathbb R$, of `Set.uIcc` of the two points.
- `heightUpper_le_heightLower` proves $H_B(x)\le H_{\bar B}(x)$ for every $x$:
  the product of the norms of the two rows of $x$ is at least
  $\|\det x\|=1$, by the ultrametric inequality.
- `volumeWeight_smul_volume` proves that for the measure $c\,\lambda$, with
  $\lambda$ the Lebesgue measure and $c\ge0$,
  $$
  v_{M_0}(x_1,x_2)=c\bigl((H_{\bar B}(x_1)-H_B(x_1))
  +(H_{\bar B}(x_2)-H_B(x_2))\bigr),
  $$
  both summands being nonnegative by the previous item.

Arthur normalizes the measure on $\mathfrak a_M$, for $F$ $p$-adic, so that
$\mathfrak a_M/\tilde{\mathfrak a}_{M,F}$ has volume $1$, where
$\tilde{\mathfrak a}_{M,F}=H_M(A_M(F))$ (p. 11). For the split torus $M_0$
this is the lattice $\mathfrak a_{M_0,F}$ (`lattice F`), and for $\mathfrak
a_{M_0,F}=\ell\mathbb Z$ the measure is $\ell^{-1}\lambda$. The definitions
here take `μa` as a parameter; the statement in `SLTwoVolumeExpansionStatement`
uses $\ell^{-1}\lambda$.

## The weighted orbital integral and the geometric side

As in `SLTwoGeometric`, an integral over $x\in M_0(F)\backslash G(F)$ is
written over $q\in G(F)/M_0(F)$ with $x=y^{-1}$, $y$ the representative
`q.out`, so that $x^{-1}\gamma x=y\gamma y^{-1}$. The integrals are Bochner
integrals.

- `orbitalProduct F dq f₁ f₂ γ` is
  $|D(\gamma)|\iint f_1(x_1^{-1}\gamma x_1)\,\overline{f_2(x_2^{-1}\gamma
  x_2)}\,dx_1\,dx_2$, the product of the orbital integrals of $f_1$ and
  $\bar f_2$ at $\gamma\in M_0(F)$ with the factor $|D(\gamma)|$: the weighted
  orbital integral for the weight $1$.
- `volumeOrbital F μa dq f₁ f₂ γ` is Arthur's (12.2),
  $J_{M_0}(\gamma,f)=|D(\gamma)|\iint f_1(x_1^{-1}\gamma
  x_1)\,\overline{f_2(x_2^{-1}\gamma x_2)}\,v_{M_0}(x_1,x_2)\,dx_1\,dx_2$.
- `volumeGeometricSide F μa dg dt dq f₁ f₂` is (12.9) for $SL_2$:
  $$
  \int_{G_{\mathrm{ell}}}f_1(x)\int_G\overline{f_2(y^{-1}xy)}\,dy\,dx
  -\tfrac12\int_{M_0(F)}J_{M_0}(\gamma,f)\,d\gamma .
  $$
  The Levi subgroups containing $M_0$ are $G$ and $M_0$. The term $M=G$ is
  `ellipticTerm`, whose relation to Arthur's
  $\int_{\Gamma_{\mathrm{ell}}(G(F))}J_G(\gamma,f)\,d\gamma$ (here $v_G=1$) is
  explained in `SLTwoGeometric`. For $M=M_0$ the coefficient is
  $|W_0^{M_0}|\,|W_0^G|^{-1}=1/2$ and the sign is
  $(-1)^{\dim(A_{M_0}/A_G)}=-1$; the elliptic classes of $M_0(F)$ are its
  elements, with the measure `dt`.

## The distribution $J$

Arthur derives Theorem 12.2 from the expansion of the truncated distribution
$\tilde J(f)$ by (12.13),
$$
\tilde J(f)=\sum_{Q\in\mathcal F}|W_0^{M_Q}|\,|W_0^G|^{-1}
(-1)^{\dim(A_Q/A_G)}J^{M_Q}_{\mathrm{geom}}(f_Q)\,c'_Q,
$$
where $J^{M_Q}_{\mathrm{geom}}$ is (12.9) for $M_Q$, $f_Q$ is the constant term
of $f$ along $Q$, and the $c'_Q$ come from the $(G,M)$-family (12.12) that
compares the lattice weight $\tilde v_M$ with $v_M$. For $SL_2$ the groups
$Q\ne G$ in $\mathcal F$ are $B$ and $\bar B$, and their terms are multiples
of $\int_{M_0(F)}f_{1,Q}(t)\overline{f_{2,Q}(t)}\,dt$, which equals the
integral of `orbitalProduct` by Harish-Chandra's descent
$|D(t)|^{1/2}\int_{M_0(F)\backslash G(F)}f(x^{-1}tx)\,dx=f_B(t)$ for regular
$t$ and compatible measures. Concretely: for $F$ $p$-adic and $T\in\mathfrak a_{M_0,F}=\ell\mathbb Z$
with $T\ge0$ large, the endpoints of the segment counted by `truncatedWeight`
lie in $\mathfrak a_{M_0,F}$ and are $2T/\ell-v_{M_0}(x_1,x_2)$ steps of length
$\ell$ apart, with $v_{M_0}$ for the measure $\ell^{-1}\lambda$, so the
segment contains $2T/\ell+1-v_{M_0}(x_1,x_2)$ lattice points and
$\tilde v_{M_0}=1-v_{M_0}$. Then the expansion of `SLTwoGeometric` reads
$$
\tilde J(f)=\int_{G_{\mathrm{ell}}}f_1(x)\int_G\overline{f_2(y^{-1}xy)}\,dy\,dx
+\tfrac12\int_{M_0(F)}\mathrm{orbitalProduct}(\gamma)\,d\gamma
-\tfrac12\int_{M_0(F)}J_{M_0}(\gamma,f)\,d\gamma ,
$$
and the middle term is the contribution of $B$ and $\bar B$ to (12.13).

- `volumeDistribution F dg dt dq δ f₁ f₂` is
  $J(f)=\tilde J(f)-\tfrac12\int_{M_0(F)}\mathrm{orbitalProduct}(\gamma)\,d\gamma$,
  where $\tilde J(f)$ is `localDistribution` for the centre
  $Z=\{\pm1\}$ (here also $C=A_G(F)Z(F)=Z$), the image of `dg` on
  $SL_2(F)/Z$ on both quotients, and the parameter $\delta$ of the region
  $\delta|T|\le\alpha(T)$.

The statement that $J(f)$ equals the geometric side (12.9) is
`SLTwoVolumeExpansionStatement`; this file defines the terms and does not
prove it.
