# Constant term of the unfolded split contribution for SL₂

For $G=\mathrm{SL}_2(F)$ write $M$ for its diagonal torus and $Q=G/M$.
In the notation of `SLTwoTransition`, `splitDensity` multiplies
`orbitalDensity` by the normalized absolute discriminant. Thus at
$z=(\gamma,q_1,q_2)$ with representatives $g_1,g_2$ it is

$$
 b(z)=|D(\gamma)|f_1(g_1\gamma g_1^{-1})
                  \overline{f_2(g_2\gamma g_2^{-1})}.
$$

`splitTruncation` integrates $b(z)U_T(q_1,q_2)$ over $M\times Q\times Q$
with $dt\otimes dq\otimes dq$, where $U_T$ is `orbitalCutoff` from
`SLTwoTorusAverage`. This expression is the split orbital contribution
in unfolded coordinates before multiplying by $1/2$. The module does
not derive the unfolding of the group kernel.

Assume a locally compact, second countable ultrametric normed field,
Borel measurable structure on $G$, height lattice $\ell\mathbb Z$ with
$\ell>0$, sigma-finite measures $dt,dq$ and left invariance of $dt$ with
mass one on norm-one units. Let $v$ be the orbital volume weight for
$\ell^{-1}ds$. Suppose $b$ and $bv$ are integrable for the product
measure and `UniqueConstantTerm` holds on the lattice along the region
filter with parameter one.

`splitTruncation_hasConstantTerm` proves integrability of the truncated
density at every lattice parameter, integrability of `weightedOrbital` over
$M$, and the constant term identity for $0<\delta\le 2$

$$
 \operatorname{CT}\int b(z) U_T(q_1,q_2)\,dz
 = \int_M \widetilde J_M(\gamma,f_1\otimes\overline{f_2})\,dt(\gamma),
$$

where the right integrand is `weightedOrbital` in `SLTwoGeometric`.
The integrated comparison applies to the projection onto $Q^2$. The
quotient map has open preimages of open sets, and second countability
passes from matrix entries to $G$ and the quotient, so the product has
measurable open sets. The constant coefficient is $\int b-\int bv$.
`integral_splitDensity_sub` applies Fubini to the difference, first in
$\gamma$ and then on almost every fiber in the two orbital variables.
`constantWeight_eq` identifies $1-v$ with the lattice constant weight
using the uniqueness hypothesis. The discriminant stays in the integrand
throughout, so no division by a possibly vanishing discriminant occurs.
