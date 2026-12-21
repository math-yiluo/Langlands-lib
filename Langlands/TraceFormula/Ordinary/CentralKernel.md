# Central projection for pairings with periodic kernels

James Arthur, *A stable trace formula I. General expansions*
(`arthur-stable-trace-formula-I`, SHA-256
`16d531cfb5fec53364b51b35fa2fa63b333d768f393af9b486393261179b17cb`),
§2 pp. 24–25, projects both tests and distributions. Here is a direct
proof of independence of the lift for distributions given by continuous
periodic kernels. It allows kernels with several central characters.

Let $H$ be a second countable topological group with a left invariant
$s$-finite Borel measure $\mu$ finite on compact sets. The intended group
is $G(\mathbb A)^1$. Let $Z$ be a central subgroup, $\Gamma\le Z$ with
$Q=\Gamma\backslash Z$ compact, and $\zeta$ a continuous circle character
of $Z$ trivial on $\Gamma$. The finite Borel measure $\nu$ on $Q$ is
right invariant. On $Z$ take a right invariant measure $dz$ and on
$Z\backslash H$ a measure $\eta$ compatible with $(\mu,dz)$ in the sense
of `QuotientIntegration.IsCompatible`. No normalization of $\nu$ to mass
one is needed.

For a continuous $k:H\to\mathbb C$ with $k(\gamma x)=k(x)$, consider the
bilinear pairing $J_k(f)=\int_H f(x)k(x)\,d\mu(x)$ for $f\in C_c(H)$.
For instance, a continuous matrix coefficient of a representation trivial
on $\Gamma$ has this periodicity. Define

$$
 K(q,x)=k(z^{-1}x)\zeta(z),\qquad
 k_\zeta(x)=\int_Q K(q,x)\,d\nu(q),\qquad q=\Gamma z.
$$

These are `dualOrbit` and `kernelCoeff`. Centrality and periodicity make
$K$ independent of the representative. Joint continuity follows by pulling
back along the open quotient map times the identity. Compactness gives
continuity of $k_\zeta$. Right translation of $q$ proves
$k_\zeta(ax)=\zeta(a)k_\zeta(x)$ for $a\in Z$.

Write $f_z(x)=f(zx)$ and $P_\zeta f(x)=\int_Z f(zx)\zeta(z)\,dz$ as in
`CentralLift`. The theorems `average_pairing` and `average_pairing_quotient`
give the absolutely convergent identities

$$
 \int_Q J_k(f_z)\zeta(z)\,d\nu(\Gamma z)
 =\int_H f(x) k_\zeta(x)\,d\mu(x)
 =\int_{Z\backslash H} P_\zeta f(x)k_\zeta(x)\,d\eta(Zx).
$$

For the first equality, move translation off $f$ by left invariance. The
resulting product integrand $f(x)K(q,x)$ is continuous and supported in
$Q\times\operatorname{tsupp}(f)$, so Fubini applies. For the second, use
the quotient integral formula on $f k_\zeta$ and the transformation law.
Thus `average_pairing_congr` identifies the averages for any two lifts
with equal projections. This argument alone does not represent a general
trace distribution by a continuous kernel.
