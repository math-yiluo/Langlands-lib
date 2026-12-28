# A common truncation asymptotic for SL₂

`localTruncation_of_weyl` proves `SLTwoLocalTruncationStatement` from
`SLTwoConvergenceStatement` and `IsOrdinaryWeylFamily`. The latter is the
one-function Weyl integral of [SLTwoUnfolding](SLTwoUnfolding.md) for each
locally compact, nontrivially normed ultrametric field of characteristic zero,
with Borel measurable structure on $G=\mathrm{SL}_2(F)$. It quantifies over
Haar measures $dg$ on $G$ and $dt$ on the diagonal subgroup $M$, with the
norm-one part of $M$ of mass one, and over σ-finite Weil quotient measures
$dq$ on $Q=G/M$. This reduction uses no uniqueness theorem for exponential
polynomials.

## The constant before identification

Write $D$ for `splitDensity` on $M\times Q\times Q$, including the
absolute discriminant factor. Write $v$ for the orbital volume weight on
$Q\times Q$ using Lebesgue measure divided by the lattice step $\ell$.
With $d\mu=dt\,dq\,dq$, `integratedConstant` is

$$
  \operatorname{ellipticTerm}(f_1,f_2)
  +\tfrac12\left(\int D\,d\mu-\int Dv\,d\mu\right).
$$

This expression comes from the affine comparison in
[SLTwoTorusAverage](SLTwoTorusAverage.md). It keeps the two integrals
separate. Identification with a formula defined by extracting a unique
constant term is a further step.

`asymptotic_of_weyl` assumes a positive generator $\ell$, the normalized
measures and Weyl identity, and absolute integrability of the elliptic
density, $D$ and $Dv$. The two tests are continuous and transform by
the inverse of the same central character. The first has compact support.
The integrated cutoff estimate applied to the projection onto $Q\times Q$
gives both finite-cutoff integrability and the split asymptotic at
$\delta=1$. The elliptic limit from [SLTwoUnfolded](SLTwoUnfolded.md)
is an asymptotic with constant polynomial. Adding these with coefficients
$1$ and $1/2$ and using `truncatedKernel_eq_unfolded` at every lattice
point gives the claimed constant for the original central quotient kernel.
For $0<\delta\le 1$ the regular filter equals the one at $1$. For
$\delta\ge 1$ its defining inequality implies the one at $1$. Thus the
same asymptotic works for every $\delta>0$, including the vacuous limit
when $\delta>2$.

## Specialization to the Hecke statement

[SLTwoKernelBounds](SLTwoKernelBounds.md) proves the two kernel
integrability assertions directly. For the asymptotic, choose a uniformizer
and use [SLTwoSlice](SLTwoSlice.md) to construct normalized measures for
the given $dg$. Apply [SLTwoAbsolute](SLTwoAbsolute.md) to obtain
σ-finiteness and the three density bounds from orbital convergence on the
absolute values of the tests. The Weyl hypothesis now applies, giving the
constant above. The proof keeps both the convergence and Weyl hypotheses.
