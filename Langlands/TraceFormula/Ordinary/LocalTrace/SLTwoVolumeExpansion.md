# Corrected geometric expansion with the volume weight on SL₂

`volumeExpansion` proves [SLTwoVolumeExpansionStatement](SLTwoVolumeExpansionStatement.md)
by applying [volumeExpansion_of_geometric](SLTwoTransition.md) to
[uniqueConstantTerm](ConstantTermUnique.md),
[geometricExpansion](SLTwoGeometricExpansion.md) and
[convergence](SLTwoConvergence.md).

For the two Hecke tests with common inverse central character, use the
lattice expansion at $0<\delta\le 2$ with the given group Haar measure,
diagonal Haar measure $dt$ of mass one on the norm-one subgroup, and
compatible quotient measure. The statement also supplies $\ell>0$ with
height lattice $\ell\mathbb Z$. The volume weight $v$ uses $\ell^{-1}$
times Lebesgue measure on the height line.

By uniqueness on this lattice, [constantWeight_eq](SLTwoWeightComparison.md)
identifies the signed lattice weight with $1-v$. Write $P(\gamma)$ for
`orbitalProduct` and $V(\gamma)$ for `volumeOrbital` on the diagonal torus
$M$. At each regular $\gamma$, convergence allows subtraction under the two
quotient integrals, so `weightedOrbital_eq_sub` gives the lattice orbital
term $P(\gamma)-V(\gamma)$. At a singular $\gamma$ the discriminant factor
makes all three terms zero.

Convergence also gives integrability of $P$ and $V$ on $M$. With $E$ the
elliptic term, the correction defining `volumeDistribution` gives

$$
 E+\tfrac12\int_M(P-V)\,dt-\tfrac12\int_M P\,dt
 = E-\tfrac12\int_M V\,dt.
$$

The right side is `volumeGeometricSide` for the specified height measure.
