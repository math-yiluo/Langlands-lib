# Counting with only maximal proper constant terms

Fix an Arthur projection ray $T_0+a v$ on the canonical automorphic quotient. Consider an orthonormal family of discrete eigenrows at a compact open finite level, represented on the norm-one quotient by continuous rational-invariant functions. Assume the following properties.

* Constant terms at proper standard parabolics missing more than one simple root vanish.
* For every nonnegative displacement on the ray and every pair of rows the one-sided cutoff products are integrable on the maximal parabolic quotients.
* Each maximal proper parabolic satisfies `HasPolynomialFaceModes` at its initial cutoff. In the real normal coordinate $x=b+w t$ for some $w>0$, this requires a finite orthogonal exponential mode pairing on every finite selection of rows of spectral size at most $R\ge1$. The initial boundary rank is at most $B R^k$, uniformly under positive scalar normalization of the pairing.

`IsArthurProjectionRay.eigenrowBound_of_maximal` gives polynomial counting for the fixed discrete part in any submodule covered by the closed span of these rows. The finite level lies inside the maximal compact, and the frame spans the smooth model. Neither the mode estimates nor the integrability hypothesis are established here.

## Derivation

`MaximalFaceIntegral` computes the one-sided pairing with the tail as a sum of half-line integrals. In a face indexed by the omitted root $\alpha$, the lower endpoint is $\omega_\alpha(T_0)+a\omega_\alpha(v)$. The affine change of variable with $b=\omega_\alpha(T_0)$ moves the lower endpoint in $t$ to $a\omega_\alpha(v)/w$. The Jacobian $w$ multiplies the positive Haar constant. This is the scalar normalization used in the face hypothesis. The speed is nonnegative by positivity of the full weight on the chosen ray.

`IsArthurProjectionRay.maximal_boundary` applies the direct sum estimate of `RayBoundaryModes` and bounds the sum of the face polynomials by the sum of their coefficients times $R$ raised to the maximum of their degrees. The finite supremum also handles an empty set of faces. `RayBoundaryCount` then gives the eigenrow bound by compression, with the rank loss controlled by this polynomial.
