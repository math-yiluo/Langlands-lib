# The geometric expansion of the local distribution for SL₂

Sources: James Arthur, *A local trace formula*, Publ. Math. IHÉS 73 (1991)
(`arthur-1991-local-trace-formula`, SHA-256
`5e00ef6f25bc851238023223a2025e3e81aea6d37aa2e3faa058032ea36eca97`); printed
pages: the geometric expansion (3.4)–(3.5) of $K^T(f)$ on p. 21,
Proposition 4.5 on p. 34, and (6.5), (6.6) and Proposition 6.1 with Remark 2
on pp. 46–47. Central data: J. Arthur, *A stable trace formula III*
(`arthur-stable-trace-formula-III`, SHA-256
`47e66b17ffa93aa45ef0be2ccedabfb250685e04521dadcef6874c8dff8e63db`), §6,
p. 74, where the test function is $f=f_1\times\bar f_2$.

`SLTwoGeometricExpansionStatement` is the geometric expansion of the
preliminary distribution $\tilde J(f)$ for $G=SL_2$ over a nonarchimedean local
field of characteristic zero. The equality is motivated by Arthur's Proposition 4.5 and
Proposition 6.1. This file states the theorem and does not prove it.

## Statement

Let $F$ be a locally compact, nontrivially normed field of characteristic
zero with an ultrametric absolute value, that is, a nonarchimedean local
field of characteristic zero. Let $SL_2(F)$ carry a Borel
$\sigma$-algebra. The statement concerns:

- a Haar measure `dg` on $SL_2(F)$;
- a Haar measure `dt` on the diagonal torus $M_0(F)$ (`diagonal F`), with
  `dt {t | ‖t₀₀‖ = 1} = 1`. This set is the kernel of $H_0$, and
  $\mathrm{vol}=1$ is Arthur's normalization on p. 43;
- a measure `dq` on $SL_2(F)/M_0(F)$ with `IsWeilQuotient F dg dt dq`, the
  quotient of `dg` by `dt`;
- a character `ζ` of the centre $Z=\{\pm1\}$ with values in the unit circle;
- functions `f₁`, `f₂` on $SL_2(F)$ that are locally constant, compactly
  supported and satisfy $f_i(zx)=\zeta(z)^{-1}f_i(x)$ (`IsEquivariant`);
- a real number `δ` with $0<\delta\le2$.

Let `ν` be the image of `dg` on $SL_2(F)/Z$. The statement asserts
$$
\tilde J(f_1\times\bar f_2)=\int_{G_{\mathrm{ell}}}f_1(x)\int_{G(F)}
\overline{f_2(y^{-1}xy)}\,dy\,dx+\frac12\int_{M_0(F)}
\tilde J_{M_0}(\gamma,f_1\times\bar f_2)\,d\gamma .
$$
On the left is `localDistribution ν ν (truncationData F) (lattice F) root δ f₁ f₂`
of the module `Kernel`. It selects a constant term, when one exists, along
$T\to\infty$ in the lattice $\mathfrak a_{M_0,F}$ with $\delta|T|\le2T$, of
the truncated kernel $K^T(f)$, with default value zero. The truncation data are those of the module
`SLTwoTruncation`. On the right is `geometricSide F dg dt dq f₁ f₂` of the
module `SLTwoGeometric`: the term $M=G$ (`ellipticTerm`) plus one half of the
integral of the weighted orbital integrals $\tilde J_{M_0}(\gamma,f)$
(`weightedOrbital`). These use the weight $\tilde v_{M_0}$
(`constantWeight`), the constant term of the lattice-point weight
$v_{M_0}(x_1,x_2,T)$.

## Relation to Arthur's results

- Central data. Since $Z$ is finite and `ν` is the image of `dg`, the
  integral over $SL_2(F)/Z$ of a $Z$-invariant function is its integral over
  $SL_2(F)$ against `dg`. This holds for the integrands of the kernel and
  of the truncated kernel, because $\zeta$ is unitary and $-1\in K$. So
  $K^T(f)$ is Arthur's truncated kernel (3.3) for the function
  $f_1\times\bar f_2$ on $G(F)\times G(F)$, with $f_1,\bar f_2$ in the Hecke
  algebra.
- Proposition 4.5 shows that $K^T(f)-J^T(f)$ tends to $0$ as $T\to\infty$
  with $d(T)\ge\delta\|T\|$. For $SL_2$, $d(T)=\alpha(T_B)=2|T|$. By (6.5)
  and Proposition 6.1, $J^T(f)$ is an exponential polynomial in $T$ for $T$
  in the lattice and the positive chamber, and its constant term is
  $\tilde J(f)$. The condition $\delta|T|\le\alpha(T)=2T$ of `regionFilter`
  with $0<\delta\le2$ picks out exactly these nonnegative lattice points.
  Remark 2 after Proposition 6.1 states that $\tilde J(f)$ is independent
  of the chamber. Proposition 6.1 expands $\tilde J(f)$ over the Levi subgroups
  $M_0$ and $G$ with coefficients $|W_0^M|\,|W_0^G|^{-1}$, namely $1/2$ and
  $1$. The module `SLTwoGeometric` explains how its definitions match these
  terms. In particular, the term $M=G$ is written over the regular elliptic
  set by the Weyl integration formula (2.2).
- For $\delta>2$ the region in `regionFilter` contains only $T=0$, so the
  filter is trivial. The statement excludes these $\delta$.
- The statement asserts only the equality of the two values. Part 3 of
  `SLTwoLocalTruncationStatement` separately asserts existence of an
  asymptotic constant term. Given existence, `UniqueConstantTermStatement`
  in `ConstantTermUniqueStatement` identifies the selected value with that
  constant term for $0<\delta<2$ by taking $T_0=1$. At $\delta=2$ the
  filter is identical to the filter at $\delta=1$.
- Arthur's $|D(\gamma)|$ is the normalized absolute value of the
  discriminant (`normalizedAbs`). The heights use the given norm of $F$,
  which may be any positive power of the normalized absolute value. This
  power rescales $H_0$, the lattice and $T$ together, and does not change
  either side.

## Route of a proof

1. Reduce to Arthur's setting by the central-data remark above, rewriting
   both sides with `dg`.
2. Prove the geometric expansion (3.4)–(3.5) of $K^T(f)$. Insert the
   expansion (2.3) of $K(x,x)$, obtained from the Weyl integration formula,
   into (3.3). Then change variables
   $x=x_1^{-1}ax_2$ with $a\in M_0(F)$ to obtain the weight
   $u_{M_0}(x_1,x_2,T)$.
3. Compare $u_{M_0}$ with $v_{M_0}$ (Lemma 4.4 and Proposition 4.5), using
   Harish-Chandra's bounds on orbital integrals for the absolute convergence.
4. For lattice points $T\ge0$, compute $v_{M_0}(x_1,x_2,T)$ as the signed
   count $(Y_B-Y_{\bar B})/\ell+1$, which is linear in $T$. Its constant term
   is `constantWeight`. Integrate against the orbital integrals to obtain
   $\tilde J(f)$.
5. For the term $M=G$, use the Weyl integration formula over the regular
   elliptic set, as explained in `SLTwoGeometric`.
6. Identify `localDistribution` with this constant term by the uniqueness
   of the constant term along the region.
