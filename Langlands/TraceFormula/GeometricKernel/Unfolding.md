# Unfolding the rational parabolic sum

`RadicalUnfoldingStatement` states the analytic step in the equality of
the two formulas for $K_{\widetilde P}$ in Labesse–Waldspurger, *La formule
des traces tordue*, `labesse-waldspurger-2012-friday-morning-seminar`,
folder SHA-256 `5ec894a8148b92d96ef54d26f3245627224c138065bd401f535c05ec7a13cd71`,
file `1204.2888.tex`, SHA-256
`05ed4ee94565290cfd17270875e0febc0ab9683afa14101cca9873cea70611ae`,
§8.2, first display, and §10.1, the pair of displays for the kernel after
the formula for $k^T_{\mathrm{spec}}$ (lines 10267–10271).

## Scope

Let $G$ be an affine connected reductive group locally of finite type over
a number field $F$ in `Type`. Let $j:U\hookrightarrow G$ be a smooth
connected unipotent subgroup, with adelic image $N$ and rational lattice
$\Lambda$. On $A=G(\mathbb A)$ take a continuous group automorphism
$\theta$ and a circle-valued character $\omega$. Take subgroups $P,M$ of
$A$ with $P\subseteq G(F)$ and the following properties.

* Multiplication $M\times\Lambda\to P$ is bijective.
* For each $m\in M$, $a_m:n\mapsto m\theta(n)m^{-1}$ is a topological
  group automorphism of $N$ carrying $\Lambda$ onto itself.

These are structural inputs. In the twisted parabolic application $P$ and
$M$ are the rational images and $a_m$ is conjugation by $m\delta_0$.
In particular $a_1$ restricts the twist to the radical. The two measures
are `AdelicSubgroupPoints.normalizedRationalQuotientHaarMeasure` and
`AdelicSubgroupPoints.normalizedHaarMeasure` for the range of $j$. Their
common scalar is the reciprocal of the initial quotient mass.

The test $f^1$ is continuous, invariant by the positive split centre $Z$
and supported in $ZC$ for a compact $C$ (`KernelTest 1`). These are the
properties needed of the central average. The character is evaluated only
at fixed $y$ here. The assertion involves no differentiability,
$K$-finiteness or regularity of $\omega$ and makes no assertion about
extending the spectral expansion of chapter 10 or the global convergence
theorem to this test class.

## Statement and mathematical origin of the bounds

The quotient measure is a probability and the ambient measure is Haar.
Uniformly on any compact sets of $x,y$, only a finite set of $m$ and a
compact set of $n$ can contribute to the Levi integrand. For all $x,y$ the
quotient sum agrees with its formula for every representative. Both
integrands are integrable. Each Levi summand is integrable, the sum of
these integrals has sum `leviKernel`, and

$$
\int_{\Lambda\backslash N}\sum_{p\in P}\omega(y)f^1(x^{-1}p\theta(ny))\,dq
=\int_N\sum_{m\in M}\omega(y)f^1(x^{-1}n^{-1}m\theta(y))\,dn.
$$

The added support assertion isolates a justification for the exchanges.
Choose compact representatives for $\Lambda\backslash N$. Write
$n^{-1}=a_m(r b)$ with $r\in\Lambda$ and $b$ in this compact set. Then
$n^{-1}m\theta(y)=m\theta(r)\theta(by)$. Local finiteness of the ambient
rational sum on compact sets bounds $m\theta(r)$ to a finite set.
Uniqueness of multiplication and lattice preservation bound both indices,
so only finitely many compact images $a_m(r B)$ and their inverses occur.
For a fixed $m$, periodization along $\Lambda$ unfolds to $N$, and
$a_m$ preserves the normalization because it preserves the lattice.
Inversion accounts for the inverse on the left of the Levi point.
This page describes the target and its origin. The module contains no proof.
