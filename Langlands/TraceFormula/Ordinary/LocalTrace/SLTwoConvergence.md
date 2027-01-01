# Absolute convergence of the geometric terms for SL₂

`SLTwo.convergence` proves [SLTwoConvergenceStatement](SLTwoConvergenceStatement.md)
by applying `convergence_of_uniqueConstantTerm` from
[SLTwoEllipticBound](SLTwoEllipticBound.md) to `uniqueConstantTerm` from
[ConstantTermUnique](ConstantTermUnique.md). Uniqueness is used on the real
height line with one simple root, so both of its universe parameters are zero.
The locally compact, nontrivially normed ultrametric field $F$ of
characteristic zero remains in an arbitrary universe.

## Quotient measures and the kernel

Let $G=\mathrm{SL}_2(F)$, $M$ be the diagonal torus and $Z$ the centre.
The reduction `convergence_of_cartanBounds` uses the Weil formula and the
unit mass of the norm-one subgroup of $M$ to identify $dq$ on $G/M$ with
the height slice measure. Its width sublevel sets with natural number bounds
cover $G/M$ and have finite measure, giving `sigmaFinite_of_weil`.

For the kernel, the common inverse central character cancels in the product
of the first test with the conjugate of the second. With the pushforward of
$dg$ to $G/Z$, `integrable_kernel_and_diagonal` gives integrability of the
truncated diagonal for every real cutoff. The lifted density is supported
in the product of the first test support and the compact truncation set.

## Split and elliptic integrals

Local constancy and compact support bound the absolute value of the test
product by a constant times two copies of a single Cartan ball indicator.
[SLTwoCartanBounds](SLTwoCartanBounds.md) uses this domination for both
product integrals.

* On $M\times(G/M)^2$ the majorant includes the discriminant and the weight
  $1+v$, where $v$ is the volume weight for Lebesgue measure divided by the
  positive height lattice step $\ell$. For $\gamma=\operatorname{diag}(t,t^{-1})$
  with $d=t-t^{-1}\ne0$, the discriminant factor $|{-d^2}|_F$ cancels the
  two factors $|d|_F^{-1}$ from the quotient volume bounds. The remaining
  logarithmic bound is integrable on the compact torus cutoff by
  [SLTwoSplitBound](SLTwoSplitBound.md). At $d=0$ the density vanishes.
  Fubini gives integrability of `orbitalProduct` and `volumeOrbital`.
  Specializing uniqueness to $\ell\mathbb Z$ gives `constantWeight_eq`,
  identifying the constant weight with $1-v$. Thus `integral_splitDensity_sub`
  gives integrability of `weightedOrbital` by subtraction. For **every**
  regular $\gamma$, `integrable_regular_split` separately proves convergence
  on $(G/M)^2$ for all three weights by compact support and continuity.
* On the elliptic locus times $G$, `integrable_elliptic_cutoff` uses the
  finite measure of pairs with both $x$ and $y^{-1}xy$ in the cutoff. Outside
  an initial compact ball in $y$, an elliptic box bounds each section in
  $x$ up to conjugation. Multiplying its volume bound by the Cartan shell
  volume gives a summable bound of order $(n+1)2^{-n}$ on shell $n$.
  Fubini gives integrability of
  $x\mapsto f_1(x)\int_G\overline{f_2(y^{-1}xy)}\,dg(y)$ on the elliptic locus.
  For **every** elliptic $x$, `integrable_elliptic_orbit` gives absolute
  convergence of the inner integral by compactness of the inverse image of
  the second test support under $y\mapsto y^{-1}xy$.
