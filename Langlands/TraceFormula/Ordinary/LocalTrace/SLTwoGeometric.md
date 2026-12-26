# The geometric side of the local trace formula for SL₂

Source: James Arthur, *A local trace formula*, Publ. Math. IHÉS 73 (1991)
(`arthur-1991-local-trace-formula`, SHA-256
`5e00ef6f25bc851238023223a2025e3e81aea6d37aa2e3faa058032ea36eca97`); printed
pages: the measure on $\Gamma_{\mathrm{ell}}(G(F))$ on p. 16 and the Weyl
integration formula (2.2) on p. 17; the function $\sigma_M$ (3.8) on p. 22;
the weight $v_M(x_1,x_2,T)$ on pp. 30 and 42–44; (6.5), (6.6) and
Proposition 6.1 on p. 46; for comparison, (12.1), (12.2) on p. 88 and
Theorem 12.2 on p. 91.

Arthur's Proposition 6.1 expands the constant term $\tilde J(f)$ of
$J^T(f)$, to which the truncated kernel $K^T(f)$ is asymptotic, as
$$
\tilde J(f)=\sum_{M\in\mathcal L}|W_0^M|\,|W_0^G|^{-1}
\int_{\Gamma_{\mathrm{ell}}(M(F))}\tilde J_M(\gamma,f)\,d\gamma,\qquad
\tilde J_M(\gamma,f)=|D(\gamma)|\iint f_1(x_1^{-1}\gamma x_1)\,
f_2(x_2^{-1}\gamma x_2)\,\tilde v_M(x_1,x_2)\,dx_1\,dx_2,
$$
the integrals over $x_i\in A_M(F)\backslash G(F)$. This file defines the
terms of this expansion for $G=SL_2$ (Mathlib's
`SpecialLinearGroup (Fin 2) F`) over a field $F$ with an ultrametric
absolute value, for the test $f_1\times\bar f_2$ of the central-data
setting. The Levi subgroups containing the diagonal torus $M_0$ are $M_0$ and
$G$, with $|W_0^{M_0}|\,|W_0^G|^{-1}=1/2$. It uses the data of the module
`SLTwoTruncation`: $K=SL_2(\mathcal O_F)$ (`integral F`), the diagonal torus
(`diagonal F`), $H_0(\mathrm{diag}(a,a^{-1}))=\log\|a\|$ (`height F`), the
lattice $\mathfrak a_{M_0,F}$ (`lattice F`) and the simple root $\alpha(H)=2H$
(`root`).

## The maps $H_B$ and $H_{\bar B}$

The Borel subgroups containing $M_0$ are the upper triangular $B$ and the
lower triangular $\bar B$. For $x=nmk$ with $n$ in the unipotent radical,
$m\in M_0(F)$ and $k\in K$, Arthur's $H_P(x)$ is $H_0(m)$.

- `rowNorm F x i` is $\max(\|x_{i0}\|,\|x_{i1}\|)$, the norm of the row $i$
  of $x$ (rows numbered $0,1$).
- `heightUpper F x` is $H_B(x)=-\log$ of the norm of the second row, and
  `heightLower F x` is $H_{\bar B}(x)=\log$ of the norm of the first row.
- `rowNorm_mul_le` and `rowNorm_mul`: right multiplication by $K$ preserves
  the norm of each row. An entry of $xk$ is $x_{i0}k_{0j}+x_{i1}k_{1j}$, of
  norm at most the row norm by the ultrametric inequality and $\|k_{lj}\|\le1$;
  the reverse inequality applies this to $k^{-1}\in K$.
- `heightUpper_iwasawa`: if $n_{10}=0$, $n_{11}=1$, $m\in M_0(F)$ and
  $k\in K$, then `heightUpper F (n * m * k) = height F m`. The second row of
  $nm$ is that of $m=\mathrm{diag}(a,a^{-1})$, of norm $\|a\|^{-1}$.
- `heightLower_iwasawa`: if $n_{00}=1$, $n_{01}=0$, then
  `heightLower F (n * m * k) = height F m`; the first row of $nm$ is that of
  $m$, of norm $\|a\|$.

So the row formulas give $H_0(m)$ for every Iwasawa decomposition $x=nmk$.
This file does not prove that such decompositions exist.

## The weight $\tilde v_{M_0}$

- `sigma a b X` is Arthur's (3.8) for $\mathfrak a_{M_0}=\mathbb R$ with
  $Y_{\bar B}=a$, $Y_B=b$ and a regular point $\Lambda>0$. The coroot of the
  simple root of $B$ is $1$ and that of $\bar B$ is $-1$, so
  $\Delta_B^\Lambda=\emptyset$ and $\Delta_{\bar B}^\Lambda=\{-\alpha\}$. Hence
  $\varphi_B^\Lambda$ is the characteristic function of $(-\infty,0]$,
  $\varphi_{\bar B}^\Lambda$ that of $(-\infty,0)$, and
  $\sigma(X)=[X\le b]-[X<a]$.
- `sigma_of_le`: if $a\le b$ (a positive orthogonal set), $\sigma$ is the
  characteristic function of the convex hull $[a,b]$. `sigma_of_lt`: if
  $b<a$, $\sigma$ is minus the characteristic function of $(b,a)$.
- `pointUpper F x₁ x₂ T` and `pointLower F x₁ x₂ T` are
  $Y_P(x_1,x_2,T)=T_P+H_P(x_1)-H_{\bar P}(x_2)$ (p. 44) for $P=B$ and
  $P=\bar B$. Here $T_B=|T|$ and $T_{\bar B}=-|T|$ are the
  $W_0$-translates of $T$ in the closed chambers of $B$ and $\bar B$ (p. 20).
- `truncatedWeight F x₁ x₂ T` is
  $v_{M_0}(x_1,x_2,T)=\sum_{X\in\mathfrak a_{M_0,F}}\sigma(X)$, a `finsum`
  over `lattice F`. Arthur defines $v_M(x_1,x_2,T)$ as the integral of
  $\sigma_M(H_M(a),\mathcal Y_M(x_1,x_2,T))$ over
  $a\in A_G(F)\backslash A_M(F)$. For $p$-adic $F$ the kernel of $H_M$ has
  volume $1$, and the integral is this sum (p. 43). For $SL_2$,
  $A_G=1$ and $A_{M_0}=M_0$.
- `constantWeight F x₁ x₂` is $\tilde v_{M_0}(x_1,x_2)$: the constant term
  $q_0(0)$ of (6.5) of $T\mapsto v_{M_0}(x_1,x_2,T)$ (p. 46). It is
  `constantTerm (lattice F) (regionFilter (lattice F) root 1) _`, the module
  `ConstantTerm`'s constant term along $T\to\infty$ in the lattice with
  $|T|\le 2T$, that is, through the nonnegative lattice points.

As an illustration, not used or proved here: let $F$ be $p$-adic, with
$\mathfrak a_{M_0,F}=\ell\mathbb Z$, where $\ell$ is the logarithm of the
norm of the inverse of a uniformizer. For lattice points $T\ge0$, both
$Y_P$ lie in the lattice, and the sum counts lattice points with sign. It
equals $(Y_B-Y_{\bar B})/\ell+1$ in both cases of `sigma_of_le` and
`sigma_of_lt`. Hence
$\tilde v_{M_0}(x_1,x_2)=1+\big((H_B-H_{\bar B})(x_1)+(H_B-H_{\bar B})(x_2)\big)/\ell$.
This agrees with Arthur's closed formula (6.6) for this case.

## Discriminant, absolute value, elliptic set

- `discriminant F x` is the polynomial extension $4-\operatorname{tr}(x)^2$
  from the regular semisimple locus. For $x$ with distinct eigenvalues
  $\lambda,\lambda^{-1}$, the Weyl discriminant
  $D(x)=\det(1-\operatorname{Ad}(x))_{\mathfrak g/\mathfrak g_x}$ is
  $(1-\lambda^2)(1-\lambda^{-2})=-(\lambda-\lambda^{-1})^2
  =4-(\lambda+\lambda^{-1})^2$. On $\mathrm{diag}(a,a^{-1})$ it is
  $-(a-a^{-1})^2$. At a central element the polynomial is zero while
  the determinant on the zero quotient is one. The two central points are
  Haar null in the split torus over a local field of characteristic zero.
- `normalizedAbs F a` is the normalized absolute value $|a|_F$: Mathlib's
  `distribHaarChar F` at the unit $a$, the factor by which multiplication by
  $a$ scales an additive Haar measure on $F$, and $0$ at $a=0$. The weighted
  orbital integral uses $|D(\gamma)|_F$, as the Weyl integration formula
  requires. The given norm of $F$ may be any positive power of $|\cdot|_F$;
  the weight does not depend on that power, since scaling the norm scales
  $H_B$, $H_{\bar B}$ and the lattice alike.
- `ellipticSet F` is the set of $x$ whose characteristic polynomial
  $X^2-\operatorname{tr}(x)X+1$ has no root in $F$. For a nonarchimedean
  local field of characteristic zero these are the regular
  elliptic elements of $SL_2(F)$. Over such a field this polynomial
  has distinct roots, and the centralizer of $x$ is the compact group of
  norm-one elements of the quadratic extension $F[x]$. The other elements,
  central, non-semisimple or split, have noncompact centralizers. This file
  does not prove these facts.

## The terms of the expansion

The file assumes `[MeasurableSpace (SpecialLinearGroup (Fin 2) F)]`. The
quotients carry their quotient $\sigma$-algebras.

- `IsWeilQuotient F dg dt dq` says that $dq$ on $SL_2(F)/M_0(F)$ is the
  quotient of $dg$ by $dt$: for integrable $\varphi$,
  $\int\varphi\,dg=\int\int\varphi(xt)\,dt\,dq(x)$, with $x$ running through
  the chosen representatives `q.out` of the cosets. Arthur's integrals over
  $A_{M_0}(F)\backslash G(F)$ are integrals over $G(F)/M_0(F)$ after
  $x\mapsto x^{-1}$, because $G(F)$ is unimodular.
- `ellipticTerm F dg f₁ f₂` is
  $\int_{G_{\mathrm{ell}}}f_1(x)\int_G\overline{f_2(y^{-1}xy)}\,dy\,dx$, the
  term $M=G$. Since $\tilde v_G=1$ and $A_G=1$,
  $\tilde J_G(\gamma,f)=|D(\gamma)|\,O_\gamma(f_1)\,O_\gamma(\bar f_2)$ with
  $O_\gamma(h)=\int_{G(F)}h(x^{-1}\gamma x)\,dx$. By p. 16, the measure on
  $\Gamma_{\mathrm{ell}}(G(F))$ is
  $\sum_T|W(G(F),T(F))|^{-1}\int_{T(F)}$. Here $T$ runs over representatives
  of the conjugacy classes of elliptic maximal tori, each with Haar measure
  of total mass $1$. The term $M=G$ of the Weyl integration formula (2.2)
  covers exactly the regular elliptic set, which is invariant under
  conjugation. It gives
  $\int_{G_{\mathrm{ell}}}h(x)\,dx=\int_{\Gamma_{\mathrm{ell}}(G(F))}
  |D(\gamma)|\int_{G(F)}h(x^{-1}\gamma x)\,dx\,d\gamma$. Apply this to
  $h(x)=f_1(x)\,O_x(\bar f_2)$, whose second factor is invariant under
  conjugation: the result is
  $\int_{\Gamma_{\mathrm{ell}}(G(F))}\tilde J_G(\gamma,f)\,d\gamma$. The
  definition uses this form, so it needs no enumeration of the elliptic
  tori.
- `weightedOrbital F dq f₁ f₂ γ` is $\tilde J_{M_0}(\gamma,f_1\times\bar f_2)$
  for $\gamma\in M_0(F)$:
  $|D(\gamma)|_F\iint f_1(y_1\gamma y_1^{-1})\,\overline{f_2(y_2\gamma y_2^{-1})}
  \,\tilde v_{M_0}(y_1^{-1},y_2^{-1})\,dq(y_1)\,dq(y_2)$. Mathematically the
  integrand does not depend on the representatives $y_i$. Since $\gamma$
  commutes with $M_0(F)$, the values of $f_i$ do not change when $y_i$ is
  replaced by $y_it$. Moreover $H_B(tx)=H_0(t)+H_B(x)$ and
  $H_{\bar B}(tx)=H_0(t)+H_{\bar B}(x)$ for $t\in M_0(F)$, so replacing $x_i$
  by $tx_i$ moves both points $Y_P$ by $\pm H_0(t)$, a lattice vector. This
  leaves the sum over the lattice unchanged.
- `geometricSide F dg dt dq f₁ f₂` is `ellipticTerm` plus $1/2$ times the
  integral of `weightedOrbital` over $M_0(F)$ against $dt$. Since $M_0$ is a
  torus, $\Gamma_{\mathrm{ell}}(M_0(F))$ is $M_0(F)$. Its measure is the
  Haar measure fixed on $A_{M_0}(F)=M_0(F)$, the same one that defines the
  quotient measure.

The module `SLTwoGeometricStatement` states that `geometricSide` equals the
preliminary distribution `localDistribution` of the module `Kernel` for $SL_2(F)$.

## Comparison with the expansion (6.3) of STF III

The geometric side (4.1) of J. Arthur, *On elliptic tempered characters*,
Acta Math. 171 (1993), p. 98, quoted as (6.3) in *A stable trace formula
III*, has its terms defined as in §12 of the 1991 paper. It is the
expression (12.9) of Theorem 12.2 there. Its weight is the function
$v_M(x_1,x_2)$ of (12.1): the volume of the convex hull of
$\{-H_P(x_2)+H_{\bar P}(x_1)\}$. The expansion carries the sign
$(-1)^{\dim(A_M/A_G)}$. For $SL_2$ and $M_0$, with the measure on
$\mathfrak a_{M_0}$ for which the lattice has covolume $1$, this volume is
$\big((H_{\bar B}-H_B)(x_1)+(H_{\bar B}-H_B)(x_2)\big)/\ell$. By the
illustration above, $\tilde v_{M_0}$ is $1$ minus this. For $p$-adic $F$
and this normalization, the constant term $\tilde J(f)$ therefore differs from the expression in
(6.3) by $\tfrac12\int_{M_0(F)}|D(\gamma)|\,O_\gamma(f_1)\,O_\gamma(\bar f_2)
\,d\gamma$ (the orbital integrals over $M_0(F)\backslash G(F)$). This file
defines the terms of Proposition 6.1, not those of (12.2).
