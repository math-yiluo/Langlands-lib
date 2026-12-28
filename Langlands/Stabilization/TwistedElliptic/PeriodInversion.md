# Fourier inversion at one for densities with open periods

The analytic step of Labesse (2001), §3.3, p. 429 is Fourier inversion
on a compact abelian group $X$. `period_inversion` proves the version
needed for a continuous density $f$ invariant under an open subgroup $U$.
It uses a Haar measure $m$ with arbitrary normalization and the positive
character convention
$$\widehat f(\chi)=\int_X \chi(x)f(x)\,dm(x).$$
The assertion is unconditional summation of these coefficients over the
Pontryagin dual, with sum $m(X)f(1)$.

The discrete quotient $X/U$ is compact, hence finite. `inflate` uses
Mathlib's correspondence of circle and complex characters on finite
abelian groups to pull its characters back to $X$. The pullback is
injective, and a continuous character trivial on $U$ factors through it
by the quotient universal property. Translation by a period $u$ shows
that a coefficient equals itself times $\chi(u)$, so every nonzero
coefficient is in this finite family.

`sum_inflate` moves the finite sum into the integral. Mathlib's finite
orthogonality identity `AddChar.sum_apply_eq_zero_iff_ne_zero` makes the
resulting character sum zero outside $U$. On $U$ the function agrees
with the constant $f(1)$. It therefore suffices to evaluate the sum for
a constant, where the translation argument leaves only the trivial
character. This comparison retains the full Haar mass without a separate
calculation of the measure of $U$.
