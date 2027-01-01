# Fourier expansion of the split term in the SL₂ kernel distribution

Let $F$ be a locally compact nontrivially normed ultrametric field,
$G=\mathrm{SL}_2(F)$ and $T$ its diagonal torus. Fix a uniformizer $\pi$,
Borel Haar measures $dg,dt$ with the unit subgroup of $T$ of mass one,
and a Weil quotient measure $dq$ for $G/T$. Let $f,g$ belong to
`π.SphericalSchwartz ζ` for the same unitary character $\zeta$ of the
center. This Schwartz space uses the spherical weight.

Put $P=\widehat K\times (S^1)^{\{*\}}$ with $K=$ `normOne F`. A parameter
$p=(\chi,a)$ gives the character $\chi_p=$ `π.twist χ a` of $T$.
Give $P$ its Borel structure and use the measure $d\lambda$ given by the
sum over $\chi$ of left-invariant probability on the twist variable.
For the single normalized orbital integral $O_w(f,t)$ from
`SLTwoOrbitalPairing`, define `orbitalFourier` by

$$
 A_w(f,p)=\int_T O_w(f,t)\chi_p(t)\,dt.
$$

Put $b=$ `π.scaledWidth`. Then `splitFourierDensity` is

$$
 B(f,g,p)=A_b(f,p)\overline{A_1(g,p)}+A_1(f,p)\overline{A_b(g,p)}.
$$

`kernelDistribution_fourier` proves that $B$ is integrable and that

$$
 \pi.\mathrm{kernelDistribution}(dg)(f\otimes\overline g)
 =\mathrm{ellipticTerm}(dg,f,g)-\tfrac12\int_P B(f,g,p)\,d\lambda(p).
$$

This is a partial Fourier expansion of the geometric formula. The elliptic
term remains in geometric form. The coefficients are defined by orbital
integrals, with no identification with traces of induced representations.

## Central character and derivation

`centerDiagonal` includes the center in $T$. A central element $z$ is a
scalar with square one, so translation by it multiplies the eigenvalue
gap by the scalar and preserves the discriminant. The scalar also commutes
with the conjugating representative. Thus `singleOrbital_center` gives
$O_w(f,zt)=\zeta(z)^{-1}O_w(f,t)$. Invariance of $dt$ implies that a
nonzero coefficient requires $\chi_p(z)=\zeta(z)$. The scalar has norm
one, so `twist_center` computes this restriction from $\chi$ alone.
`splitFourierDensity_center` gives the same restriction whenever $B$ is
nonzero, by applying it to the first factor of each summand.

For continuous weights $u,w$ bounded in absolute value by $1+b$,
`orbitalFourier_pair` applies `integral_diagonalFourier_pair` to
$O_u(f,\cdot)$ and $O_w(g,\cdot)$. Their $L^1$ and $L^2$ estimates come
from `SLTwoOrbitalTransform` via the value-preserving equivalence
`π.sphericalEquiv`. This proves absolute convergence on the character
side and equality with the orbital pairing. Apply this twice, to
$(b,1)$ and $(1,b)$, in `kernelDistribution_pairings`. Linearity of
the integral gives the displayed formula.
