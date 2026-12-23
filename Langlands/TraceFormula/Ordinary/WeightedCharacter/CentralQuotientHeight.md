# Minimal height on a central coset

For a closed central subgroup $C$ of a locally compact second countable
Hausdorff group $G$, put

$$\tau(g)=\inf_{z\in C}\sigma(zg).$$

`CentralQuotientHeightStatement` takes a continuous nonnegative real height
$\sigma$ with compact sublevel sets and bi-invariant under a compact open
subgroup $K$. The infimum defining `centralInfHeight` is attained on each
coset. The resulting function is nonnegative, continuous, left $C$-invariant
and bi-invariant under the same $K$. Its sublevel at $N$ is contained in the
product of $C$ with the original sublevel at $N$.

Suppose $\Xi$ is continuous, real valued and left $C$-invariant. Use Haar
measures on $G$ and $C$, with right invariance on $C$, and a compatible measure
on $C\backslash G$. If the nonnegative integral of
$\Xi^2(1+\sigma)^{-s}$ on $G$ is finite for a real $s$, then
$\Xi^2(1+\tau)^{-s}$ is integrable on the quotient for the same $s$.

This internal result supplies the quotient weight conditions for
`RGroup.SchwartzData`. Its ingredients are compact minimization, invariance
under a compact open subgroup and the nonnegative Weil formula. The key lower
bound comes from integrating along the translate of $C\cap K$ through a
minimizing representative.
