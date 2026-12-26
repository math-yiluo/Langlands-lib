# The geometric expansion of the local trace formula for SL₂

Sources: James Arthur, *A local trace formula*, Publ. Math. IHÉS 73 (1991)
(`arthur-1991-local-trace-formula`, SHA-256
`5e00ef6f25bc851238023223a2025e3e81aea6d37aa2e3faa058032ea36eca97`), printed
pages: the measures on $\mathfrak a_M$ on p. 11, Proposition 6.1 on p. 46,
(12.1), (12.2) on p. 88, Theorem 12.2 with (12.9) on p. 91, (12.12), (12.13)
on p. 92; James Arthur, *On elliptic tempered characters*, Acta Math. 171
(1993) (`arthur-1993-elliptic-tempered-characters`, SHA-256
`252586bd9b5a50d81757ffb361c0d1836dabf3a421273066818dd56dab9be2c9`), (4.1) on
pp. 98–99; James Arthur, *A stable trace formula III* (2003)
(`arthur-stable-trace-formula-III`, SHA-256
`47e66b17ffa93aa45ef0be2ccedabfb250685e04521dadcef6874c8dff8e63db`), §6,
(6.3) on p. 76.

## Statement

`SLTwoVolumeExpansionStatement` asserts: let $F$ be a nonarchimedean local
field of characteristic zero, that is, a locally compact, nontrivially normed
field of characteristic zero whose absolute value is ultrametric. Let

- $dg$ be a Haar measure on $SL_2(F)$ (a Borel measurable structure on
  $SL_2(F)$ being given),
- $dt$ the Haar measure on the diagonal torus $M_0(F)$ for which
  $\{\mathrm{diag}(a,a^{-1}):\|a\|=1\}$, the kernel of $H_0$, has volume $1$,
- $dq$ a measure on $SL_2(F)/M_0(F)$ satisfying the Weil formula
  `IsWeilQuotient F dg dt dq`,
- $\ell>0$ with `lattice F` $=\ell\mathbb Z$, and $\ell^{-1}\lambda$ the
  measure on $\mathfrak a_{M_0}=\mathbb R$, $\lambda$ the Lebesgue measure,
- $\zeta$ a character of the centre $Z=\{\pm1\}$ with values in the unit
  circle,
- $f_1,f_2$ locally constant, compactly supported functions on $SL_2(F)$ with
  $f_i(zx)=\zeta(z)^{-1}f_i(x)$ for $z\in Z$,
- $0<\delta\le2$.

Then
$$
J(f_1\times\bar f_2)=\int_{G_{\mathrm{ell}}}f_1(x)\int_{SL_2(F)}
\overline{f_2(y^{-1}xy)}\,dy\,dx
-\tfrac12\int_{M_0(F)}J_{M_0}(\gamma,f)\,d\gamma,
$$
where $J(f_1\times\bar f_2)$ is `volumeDistribution F dg dt dq δ f₁ f₂`,
$G_{\mathrm{ell}}$ is the regular elliptic set, and $J_{M_0}(\gamma,f)$ is the
weighted orbital integral (12.2) with the weight $v_{M_0}$ of (12.1) for the
measure $\ell^{-1}\lambda$ (`volumeOrbital`). The right side is
`volumeGeometricSide F (ENNReal.ofReal ℓ⁻¹ • volume) dg dt dq f₁ f₂`. The
terms are defined in `SLTwoVolumeWeight`.

## Relation to the sources

The right side is (12.9) of Arthur's Theorem 12.2 for $G=SL_2$, which is also
(4.1) of *On elliptic tempered characters* and the right side of (6.3) of *A
stable trace formula III*, for the test $f_1\times\bar f_2$; the measure
$\ell^{-1}\lambda$ is Arthur's normalization of the measure on $\mathfrak
a_{M_0}$ (p. 11), and $dt$ his measure on $M_0(F)=A_{M_0}(F)$. The left side
is the truncated distribution $\tilde J(f)$ (`localDistribution`) minus the
contribution of the Borel subgroups to Arthur's (12.13); `SLTwoVolumeWeight`
explains this term. For $\ell$, a nonarchimedean local field has
`lattice F` $=\ell\mathbb Z$ with $\ell=-\log\|\varpi\|$, $\varpi$ a
uniformizer.

## Route of a proof

1. The expansion of $\tilde J(f)$ (`SLTwoGeometricExpansionStatement` in
   `SLTwoGeometricStatement`, Arthur's Propositions 4.5 and 6.1 for $SL_2$).
2. $\tilde v_{M_0}(x_1,x_2)=1-v_{M_0}(x_1,x_2)$ for the measure
   $\ell^{-1}\lambda$: for $T\in\ell\mathbb Z$, $T\ge0$, the endpoints of the
   segment in `truncatedWeight` lie in $\ell\mathbb Z$ (each is a sum of
   logarithms of norms of nonzero entries), and by `heightUpper_le_heightLower`
   and `volumeWeight_smul_volume` they are $2T/\ell-v_{M_0}$ steps apart once
   $2T\ge\ell v_{M_0}$; so $v_{M_0}(x_1,x_2,T)=2T/\ell+1-v_{M_0}(x_1,x_2)$ for
   large $T$, whose constant term is $1-v_{M_0}$ by the uniqueness of constant
   terms (`UniqueConstantTermStatement` in `ConstantTermUniqueStatement`).
3. Integrability: for regular $\gamma\in M_0(F)$ the integrands over
   $(M_0(F)\backslash G(F))^2$ are compactly supported and $v_{M_0}$ is
   locally bounded, and $\gamma\mapsto|D(\gamma)|\int\!\!\int\cdots$ is
   integrable on $M_0(F)$ for the weights $1$ and $v_{M_0}$ (Arthur 1991,
   Lemma 4.3 and the proof of Theorem 12.2). Splitting
   $\tilde J_{M_0}(\gamma,f)=\mathrm{orbitalProduct}(\gamma)-J_{M_0}(\gamma,f)$
   and integrating gives the statement.
