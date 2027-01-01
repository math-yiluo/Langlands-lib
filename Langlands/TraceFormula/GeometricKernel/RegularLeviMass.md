# Signed and absolute volumes of Levi cells

For a regular twisted class, write $C$ for its norm-one adelic centralizer
and $N$ for the kernel of all incident flag heights. For compatible measures
`L`, `L.leviMass p x` integrates the absolute value of the signed flag
weight at $cx$ over $N\backslash C$. It excludes the rational covolume.
It is nonnegative and dominates the norm of the height weight for every
unitary character. Translation invariance of the quotient measure proves
invariance under left multiplication of $x$ by $C$.

The construction uses the rational Levi cells of `LeviCells`. If $w(J)$
is the alternating integer coefficient of the sign pattern $J$ and
$V(J)$ its volume in the transported measure, then

$$
  \operatorname{leviMass}(p,x)=\sum_{w(J)\ne0}|w(J)|V(J),\qquad
  \operatorname{heightWeight}(1,p,x)=\sum_{w(J)\ne0}w(J)V(J).
$$

Both formulas hold at **every** truncation parameter. The first equality
is stated after embedding in $\mathbb C$. In particular the absolute value
still allows cancellation among flags with the same pattern. The proof
transports the integral to real coordinates, uses
`parameterDensity_one_eq_leviCells` and applies `AffineCuts.integral_eq_volumeSum`
to the absolute coefficient. `leviVolumes_eq` obtains the second identity
from `heightWeight_eq_leviVolumes` and `parameterDensity_support`.

For each fixed parameter, `parameterDensity_compact_bound_all` projects the
compact set of `regularFlagDensity_bound` by the rational centralizer
logarithm. It gives a common compact support and bound over compact families
of $x$, all sections and all characters. Hence `leviCell_subset` bounds all
cells of nonzero coefficient in one compact set. Integration gives a uniform
bound for the mass on that family. Joint measurability in real coordinates
and the outer argument implies measurability of the mass.

`leviVolumes_extrapolate` transports the finite difference identity for the
height weight to the signed volume sum along every direction. Under
`SplitRegular` and the character hypotheses of `integrated_regularFullOrbital_all`,
`integrated_regularLeviOrbital_all` substitutes this signed volume sum into
the absolutely convergent full adelic orbital formula. The character must
be continuous and trivial on rational points and on the split centre. The
integrand vanishes if the character is nontrivial on the full centralizer.
