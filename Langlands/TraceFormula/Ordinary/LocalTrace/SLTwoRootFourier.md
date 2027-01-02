# Fourier coefficients in lower root coordinates for SL₂

Use the setting and measures of `SLTwoRootDescent` with uniformizer
$\pi$. Write $t=\operatorname{diag}(a,d)$, $s=a(a-d)$, $n(v)$ for the
lower shear, and $K$ for the integral subgroup. Let $b$ be continuous on
$\mathbb R$ with

$$
 |b(w(q))| \leq 1+ w(q)/\operatorname{step}(\pi),\qquad
 w(q)=\mathrm{quotientWidth}(q),\quad q\in G/D.
$$

Both the constant one and the scaled width satisfy the bound. For a
continuous unitary diagonal character $\chi$, `rootDensity` is

$$
 |d|_F\, f(k t n(v) k^{-1})\,
 b\bigl(\log \max(\|s^{-1}v\|,1)\bigr)\,\chi(t).
$$

`integrable_rootDensity` proves absolute integrability with respect to
$dt\otimes(dg|_K\otimes dv)$ for Cartan-weight central Schwartz tests.
`orbitalFourier_rootDensity` uses the value-preserving `sphericalEquiv`
to obtain the same assertion for spherical-weight central Schwartz tests.
For $\chi$ given by `twist`, it identifies the integral with the Fourier
coefficient `orbitalFourier` with weight $b\circ w$.

This is a consequence of `singleOrbital_eq_rootDescent` and the orbital
bounds of `SLTwoOrbitalDecay` and `SLTwoOrbitalTransform`. For each
regular $t$, `rootDensity_section` proves integrability in $(k,v)$ and
computes that integral. The singular diagonal points form a null set
by `ae_regularDiagonal`. To justify Fubini, `normGroupTest` places the
pointwise norm of the test in the space with trivial central character.
It preserves bi-invariance and the defining seminorm bounds. By
`norm_rootDensity` the absolute value of the integrand equals the density
for this new test, multiplier $|b|$ and character one. The computation
of its inner integral and `integrable_singleOrbital` give the remaining
integrability in $t$. Fubini then proves the formula for the original test.
