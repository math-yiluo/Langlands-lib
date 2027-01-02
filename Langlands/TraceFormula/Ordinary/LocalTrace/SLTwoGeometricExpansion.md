# Geometric expansion with the signed lattice weight on SL₂

`geometricExpansion` proves [SLTwoGeometricExpansionStatement](SLTwoGeometricStatement.md)
for locally constant, compactly supported tests transforming by the inverse
of a common central character. Write $G=\mathrm{SL}_2(F)$, $M$ for the
diagonal torus and $Z$ for the centre. The kernel uses the image of $dg$
on $G/Z$. The geometric side uses the given Haar measure $dt$ on $M$ with
mass one on the norm-one subgroup, and the given measure $dq$ on $G/M$
satisfying `IsWeilQuotient` for $dg,dt$.

The proof applies [geometricExpansion_of_weyl](SLTwoAbsolute.md).
Applying [convergence](SLTwoConvergence.md) to the absolute values of the
tests gives σ-finiteness of $dq$ and integrability of the elliptic density
and both split densities, with weights $1$ and $v$ for the normalized
volume weight $v$. [ordinaryWeylFamily](SLTwoWeylMeasure.md) supplies the
Weyl formula used in [unfolding](SLTwoUnfolding.md) the truncated kernel
at each lattice cutoff. The split term has factor $1/2$ because the split
conjugation map pushes the discriminant-weighted measure to twice the
restriction of $dg$ to the complement of the elliptic set.

The elliptic limit and the [split asymptotic](SLTwoSplitTerm.md) give the
constant term `geometricSide`, the elliptic integral plus half the integral
of `weightedOrbital` over $M$. The proof specializes
[uniqueConstantTerm](ConstantTermUnique.md) to the height lattice at
parameter one. This identifies the signed lattice weight with $1-v$ and
also identifies the computed constant term with `localDistribution`.
Indeed, for every $0<\delta\le 2$ the inequality $\delta|T|\le 2T$ picks
out exactly the nonnegative lattice points, so `regionFilter_eq_one`
applies even at $\delta=2$.
