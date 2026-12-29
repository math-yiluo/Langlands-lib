# The maximal parabolic terms of a truncation pairing

For a maximal standard parabolic indexed by $S$, let $\alpha_S$ denote the omitted simple root. For continuous rational-invariant functions $f,g$, `maximalFacePairing` is

$$
B_S(f,g;t)=\delta_S(t)\int \overline{f_S(z_S(t,y))}\,g_S(z_S(t,y))\,dy.
$$

Here $f_S,g_S$ are the constant terms, $z_S$ is `maximalBoundaryPoint`, and $y$ runs over the norm-one Levi fundamental domain times the compact subgroup with `leviCompactMeasure`. The factor $\delta_S$ is `maximalFaceDensity`. `maximalFacePairing_eq_inner` identifies this expression with the Hilbert inner product of any two boundary vectors represented almost everywhere by the constant terms multiplied by $\sqrt{\delta_S(t)}$.

## Integral formulas

`exists_maximalFaceIntegral` gives a positive constant $c_S$ uniform in $T,f,g$. If the cutoff constant term of $g$ times $\overline f$ is integrable on the norm-one parabolic quotient, its integral is

$$
c_S\int_{\omega_{\alpha_S}(T)}^\infty B_S(f,g;t)\,dt.
$$

The pairing is absolutely integrable on this half-line. For a canonical truncation $\Lambda^T$ and Hilbert vectors $u,v$ represented by $f,g$ on the norm-one quotient, `exists_integral_maximalFaces` proves

$$
\langle u,v-\Lambda^T v\rangle =
\sum_S c_S \int_{\omega_{\alpha_S}(T)}^\infty B_S(f,g;t)\,dt.
$$

The sum ranges over the maximal proper standard parabolics. This formula assumes `VanishingLowerConstantTerms` for $g$ and `HasMaximalCutoffIntegrals` for the pair. The first condition says that proper constant terms of corank greater than one vanish. The second requires the preceding integrability hypothesis on each maximal face.

## Proof

Apply the split pairing formula of `AdelicParabolicQuotientSplitPairing` with the cutoff kernel as section. Its rational invariance, measurability and radical invariance follow from the truncation identities. Identify the two definitions of constant term using the factorization of the unipotent inclusion. `MaximalFaceCoordinate` transports both the integral and the integrability statement to a real line. The chamber cutoff becomes the indicator of the required open half-line. This gives the individual formula. Apply the maximal case of `OneSidedParabolicUnfolding` and substitute these formulas term by term. The constants can be chosen simultaneously because each individual formula is uniform.
